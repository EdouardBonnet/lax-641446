import Lax641446.ExtraSampler
import Lax641446.ProgramReduction

/-!
---
title: A common polynomial-time ordinary test family for each hardness factor
type: construction
---
Choose the field and the computed pencil before selecting repetition
parameters. Keep the same numbered tests while choosing the score
schedule. This supplies all ordinary readers for a single family
of presentations, with the line test first.
-/
namespace Lax641446.OrdinaryFamily
open Lax641446.FormulaSchedule Lax641446.ScoreWriters Lax641446.ProgramReduction

axiom build (q : ℕ) (hq : 0<q) (mix : ℝ) (hm : 0<mix) :
    ∃ (A : Calibration q) (E : Tests A mix), Nonempty (Ordinary E)

end Lax641446.OrdinaryFamily
