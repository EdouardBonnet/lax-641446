import Lax641446.LinkedMarks

/-!
---
title: Uniform vertical targets and path modes on every formula
type: theorem
---
A test reader retains all the arities after installing the public
seeds. The primitive targets depend only on those arities, so the
common indexing of the modes also preserves the marking thresholds.
-/
namespace Lax641446.CommonMenu
open Lax641446.GapReduction Lax641446.ProgramBank Lax641446.FreshWriters
open Lax641446.FormulaSchedule Lax641446.ScoreWriters Lax641446.WidthThreshold
open Lax641446.TrialCoupling Lax641446.LinkedMarks Lax641446.ConditionalWorld
open Lax641446.ScorePathMenu Lax641446.ProgramReduction Lax641446.PublicMenu
noncomputable section
open scoped Classical

variable {q : ℕ} {A : Calibration q} {mix : ℝ}

structure Shared (I : Type) (E : Tests A mix)
    (V : Menu (Option I) (fun F => (E F).bits) A.common.queries) where
  ix : ∀ F, Mode (E F).M → I
  primary : ∀ F, Lax641446.DemandWriters.Reads (V.reader none false)
    (encodeFormula F) (E F).publicSeeds.primary
  law : ∀ F, Correct F V (ix F) (E F).sampler
  match_modes : ∀ F G, ∃ r : Relabel (E F).M (E G).M,
    Rates r ∧ ∀ m, ix F m=ix G (modesMap r m)

axiom family (q : ℕ) (hq : 0<q) (mix : ℝ) (hm : 0<mix) :
    ∃ (A : Calibration q) (E : Tests A mix) (I : Type) (_ : Fintype I)
      (V : Menu (Option I) (fun F => (E F).bits) A.common.queries), Nonempty (Shared I E V)

end
end Lax641446.CommonMenu
