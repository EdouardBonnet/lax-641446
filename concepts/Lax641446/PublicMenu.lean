import Lax641446.ProgramBank
import Lax641446.OrdinaryFamily

/-!
---
title: A common indexed menu for the primary and replacement laws
type: construction
---
Use the extra index for a primary draw. Each replacement index
selects a joint pair, with the same seed for both endpoints. The
index type depends only on the calibrated sizes of the tests.
-/
namespace Lax641446.PublicMenu
open Lax641446.GapReduction Lax641446.FreshWriters Lax641446.ProgramBank
open Lax641446.DemandWriters Lax641446.ScoreWriters Lax641446.FormulaSchedule
open Lax641446.FourCalibration Lax641446.PrefixLaws Lax641446.ProgramReduction
open Lax641446.ScorePathMenu Lax641446.ExteriorSelection
noncomputable section
open scoped Classical

variable {q t o c : ℕ} {A : Calibration q} {mix : ℝ}

def Aligned (E : Tests A mix)
    (V : Menu (Option (Key t o c)) (fun F => (E F).bits) A.common.queries) :=
  (∀ F, Reads (V.reader none false) (encodeFormula F) (E F).publicSeeds.primary) ∧
  ∀ F, ∃ (et : (E F).M.system.types=t) (eo : (E F).M.system.orders=o) (ec : (E F).M.context=c),
    mapLaw (uniform _ ⟨⟨0,V.pos none F⟩⟩) (fun i => V.draw none F i false) = (E F).sampler.primary ∧
    ∀ m : Mode (E F).M,
      let j := some (key et eo ec m)
      mapLaw (uniform _ ⟨⟨0,V.pos j F⟩⟩) (fun i => (V.draw j F i false,V.draw j F i true)) =
        (E F).sampler.fresh m

axiom menu (E : Tests A mix) (P : Draws A.common.queries)
    (R : Key t o c → Draws A.common.queries × Draws A.common.queries)
    (h : ∀ F, Public P R (E F)) :
    ∃ V : Menu (Option (Key t o c)) (fun F => (E F).bits) A.common.queries, Aligned E V

axiom family (q : ℕ) (hq : 0<q) (mix : ℝ) (hm : 0<mix) :
    ∃ (A : Calibration q) (E : Tests A mix) (t o c : ℕ)
      (V : Menu (Option (Key t o c)) (fun F => (E F).bits) A.common.queries), Aligned E V

end
end Lax641446.PublicMenu
