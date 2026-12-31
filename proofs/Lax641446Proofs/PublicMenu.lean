import Lax641446.PublicMenu
import Lax641446Proofs.ProgramBank
import Lax641446Proofs.OrdinaryFamily

namespace Lax641446Proofs.PublicMenu
open Lax641446.GapReduction Lax641446.FreshWriters Lax641446.ProgramBank
open Lax641446.DemandWriters Lax641446.ScoreWriters Lax641446.FormulaSchedule
open Lax641446.FourCalibration Lax641446.PrefixLaws Lax641446.ProgramReduction
open Lax641446.ScorePathMenu Lax641446.ExteriorSelection Lax641446.PublicMenu
open Lax641446.ScoreCells
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {q t o c : ℕ} {A : Calibration q} {mix : ℝ}

theorem bijective {b : ℕ} {M : Lax641446.ExteriorSelection.Tests b}
    (et : M.system.types=t) (eo : M.system.orders=o) (ec : M.context=c) :
    Function.Bijective (key et eo ec) := by
  subst t o c
  exact Function.bijective_id

/--
---
conclusion: Lax641446.PublicMenu.menu
---
The size equalities from each public presentation identify its modes
bijectively with a single index type. Use the inverse bijection to
select the public pair. The two readers use the same seed. Returning
to the original mode cancels the reindexing and gives its joint law.
-/
theorem menu (E : Tests A mix) (P : Draws A.common.queries)
    (R : Key t o c → Draws A.common.queries × Draws A.common.queries)
    (h : ∀ F, Public P R (E F)) :
    ∃ V : Menu (Option (Key t o c)) (fun F => (E F).bits) A.common.queries, Aligned E V := by
  unfold Public at h
  choose et eo ec primary fresh using h
  let ix (F : Formula) := Equiv.ofBijective _ (bijective (et F) (eo F) (ec F))
  let I := Key t o c
  let count : Option I → Formula → ℕ
    | none,F => (E F).publicSeeds.count
    | some j,F => (E F).publicSeeds.freshCount ((ix F).symm j)
  let draw : ∀ j F, Fin (count j F) → Bool → Program (E F).bits A.common.queries
    | none,F,i,_ => (E F).publicSeeds.primary i
    | some j,F,i,side =>
      let pair := (E F).publicSeeds.fresh ((ix F).symm j) i
      if side then pair.2 else pair.1
  let readers : Option I → Bool → Draws A.common.queries
    | none,_ => P
    | some j,side => if side then (R j).2 else (R j).1
  have pos (j : Option I) (F : Formula) : 0<count j F := by
    cases j
    · exact (E F).publicSeeds.positive
    · exact (E F).publicSeeds.freshPos _
  have read (j : Option I) (side : Bool) (F : Formula) :
      Reads (readers j side) (encodeFormula F) (fun i => draw j F i side) := by
    cases j with
    | none => exact primary F
    | some j =>
      have both := fresh F ((ix F).symm j)
      have eq : key (et F) (eo F) (ec F) ((ix F).symm j)=j := (ix F).apply_symm_apply _
      rw [eq] at both
      cases side
      · exact both.1
      · exact both.2
  refine ⟨⟨count,pos,draw,readers,read⟩,primary,fun F =>
    ⟨et F,eo F,ec F,(E F).publicSeeds.primary_eq,?_⟩⟩
  intro m
  have eq (j : I) :
      mapLaw (uniform _ ⟨⟨0,pos (some j) F⟩⟩)
        (fun i => (draw (some j) F i false,draw (some j) F i true)) =
        (E F).sampler.fresh ((ix F).symm j) :=
    (E F).publicSeeds.fresh_eq _
  exact (eq (ix F m)).trans (congrArg _ ((ix F).symm_apply_apply m))

/--
---
conclusion: Lax641446.PublicMenu.family
---
Start with the ordinary readers at the chosen gap and mixing
precision. Project the parity queries and form the public primary
and replacement programs. Reindex them together on every formula.
-/
theorem family (q : ℕ) (hq : 0<q) (mix : ℝ) (hm : 0<mix) :
    ∃ (A : Calibration q) (E : Tests A mix) (t o c : ℕ)
      (V : Menu (Option (Key t o c)) (fun F => (E F).bits) A.common.queries), Aligned E V := by
  obtain ⟨A,E,⟨O⟩⟩ := Lax641446.OrdinaryFamily.build q hq mix hm
  obtain ⟨P,R,E',h⟩ := Lax641446.ProgramReduction.samplers O
  obtain ⟨V,hV⟩ := Lax641446.PublicMenu.menu E' P R (fun F => (h F).1)
  exact ⟨A,E',_,_,_,V,hV⟩

end
end Lax641446Proofs.PublicMenu
