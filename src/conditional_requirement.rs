use std::fmt::{self, Display, Formatter};

use crate::{ConditionId, Interner, Requirement, VersionSetId, VersionSetUnionId};

/// A [`ConditionalRequirement`] is a requirement that is only enforced when a
/// certain condition holds.
#[derive(Clone, Copy, Debug, Hash, Eq, PartialEq, Ord, PartialOrd)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ConditionalRequirement {
    /// The requirement is enforced only when the condition evaluates to true.
    #[cfg_attr(feature = "serde", serde(skip_serializing_if = "Option::is_none"))]
    pub condition: Option<ConditionId>,

    /// A requirement on another package.
    pub requirement: Requirement,
}

impl ConditionalRequirement {
    /// Displays the requirement together with its activating condition, if any.
    pub fn display<'i>(&'i self, interner: &'i impl Interner) -> impl Display + 'i {
        DisplayConditionalRequirement {
            interner,
            requirement: self,
        }
    }
}

struct DisplayConditionalRequirement<'i, I> {
    interner: &'i I,
    requirement: &'i ConditionalRequirement,
}

impl<I: Interner> Display for DisplayConditionalRequirement<'_, I> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.requirement.requirement.display(self.interner))?;
        if let Some(condition) = self.requirement.condition {
            write!(f, "; if ")?;
            fmt_condition(f, self.interner, condition)?;
        }
        Ok(())
    }
}

/// Parenthesize binary expressions so nested AND/OR conditions are unambiguous.
fn fmt_condition(
    f: &mut Formatter<'_>,
    interner: &impl Interner,
    condition: ConditionId,
) -> fmt::Result {
    match interner.resolve_condition(condition) {
        Condition::Requirement(version_set) => {
            write!(f, "{}", Requirement::Single(version_set).display(interner))
        }
        Condition::Binary(operator, left, right) => {
            write!(f, "(")?;
            fmt_condition(f, interner, left)?;
            match operator {
                LogicalOperator::And => write!(f, " and ")?,
                LogicalOperator::Or => write!(f, " or ")?,
            }
            fmt_condition(f, interner, right)?;
            write!(f, ")")
        }
    }
}

/// A condition defines a boolean expression that evaluates to true or false
/// based on whether one or more other requirements are true or false.
#[derive(Clone, Debug, Hash, Eq, PartialEq, Ord, PartialOrd)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(rename_all = "snake_case"))]
pub enum Condition {
    /// Defines a combination of conditions using logical operators.
    Binary(LogicalOperator, ConditionId, ConditionId),

    /// The condition is only true if the requirement is true.
    Requirement(VersionSetId),
}

/// A [`LogicalOperator`] defines how multiple conditions are compared to each
/// other.
#[derive(Clone, Copy, Debug, Hash, Eq, PartialEq, Ord, PartialOrd)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(rename_all = "snake_case"))]
pub enum LogicalOperator {
    /// The condition is true if both operands are true.
    And,

    /// The condition is true if either operand is true.
    Or,
}

// Constructs a `ConditionalRequirement` from a `Requirement` without a
// condition.
impl From<Requirement> for ConditionalRequirement {
    fn from(value: Requirement) -> Self {
        Self {
            condition: None,
            requirement: value,
        }
    }
}

impl From<VersionSetId> for ConditionalRequirement {
    fn from(value: VersionSetId) -> Self {
        Requirement::Single(value).into()
    }
}

impl From<VersionSetUnionId> for ConditionalRequirement {
    fn from(value: VersionSetUnionId) -> Self {
        Requirement::Union(value).into()
    }
}
