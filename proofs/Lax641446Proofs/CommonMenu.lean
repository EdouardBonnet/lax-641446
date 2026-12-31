import Lax641446.CommonMenu
import Lax641446Proofs.LinkedMarks

namespace Lax641446Proofs.CommonMenu
open Lax641446.GapReduction Lax641446.ProgramBank Lax641446.FreshWriters
open Lax641446.FormulaSchedule Lax641446.ScoreWriters Lax641446.WidthThreshold
open Lax641446.TrialCoupling Lax641446.LinkedMarks Lax641446.ConditionalWorld
open Lax641446.ScorePathMenu Lax641446.ProgramReduction Lax641446.PublicMenu
noncomputable section
open scoped Classical
open Lax641446.CommonMenu
set_option backward.isDefEq.respectTransparency false

open Lax641446.ExteriorSelection
variable {b d t o c : ℕ} {M : Lax641446.ExteriorSelection.Tests b}
    {N : Lax641446.ExteriorSelection.Tests d}

abbrev Vert (t c : ℕ) := Option (Fin (c+1) → Fin t)
abbrev Ord (t o c : ℕ) := Fin o × (Fin c → Fin t)

def vert {u a : ℕ} (et : u=t) (ec : a=c) : Vert u a ≃ Vert t c :=
  Equiv.cast (by subst t c; rfl)

def order {u p a : ℕ} (et : u=t) (eo : p=o) (ec : a=c) : Ord u p a ≃ Ord t o c :=
  Equiv.cast (by subst t o c; rfl)

theorem reindex (et : M.system.types=t) (eo : M.system.orders=o) (ec : M.context=c)
    (m : Mode M) : key et eo ec m =
      Equiv.sumCongr (vert et ec)
        (Equiv.sumCongr (Equiv.prodCongr (order et eo ec) (Equiv.refl Bool)) (Equiv.refl Bool)) m := by
  subst t o c
  rcases m with u|⟨i,s⟩|s <;> rfl

def rate {t c : ℕ} (p : ℝ) (f : Fin t → ℝ) (v : Vert t c) :=
  v.elim p (fun s => ∏ i, f (s i))

theorem rate_eq {u u' a a' : ℕ} {p : ℝ} {f : Fin u → ℝ} {g : Fin u' → ℝ}
    (et : u=t) (ec : a=c) (et' : u'=t) (ec' : a'=c) (he : HEq f g) (v : Vert u a) :
    rate p f v=rate p g ((vert et' ec').symm (vert et ec v)) := by
  subst t c u' a'
  rw [eq_of_heq he]
  rfl

theorem target_rate (M : Lax641446.ExteriorSelection.Tests b) (v : Vertical M) :
    target M v=rate M.p M.system.target v := by cases v <;> rfl

theorem relabel (et : M.system.types=t) (eo : M.system.orders=o) (ec : M.context=c)
    (et' : N.system.types=t) (eo' : N.system.orders=o) (ec' : N.context=c)
    (hp : M.p=N.p) (he : HEq M.system.target N.system.target) :
    ∃ r : Relabel M N, Rates r ∧ ∀ m, key et eo ec m=key et' eo' ec' (modesMap r m) := by
  let r : Relabel M N := ⟨(vert et ec).trans (vert et' ec').symm,
    (order et eo ec).trans (order et' eo' ec').symm⟩
  refine ⟨r,⟨hp,?_⟩,?_⟩
  · intro v
    rw [target_rate,target_rate,hp]
    exact rate_eq et ec et' ec' he v
  · intro m
    rw [reindex,reindex]
    rcases m with u|⟨i,s⟩|s <;> simp [modesMap,r]

/--
---
conclusion: Lax641446.CommonMenu.family
---
Keep the arity equations supplied by the ordinary readers while
installing the new seeds. The indexed targets of the primitive
system are then identical, and the common hit rate handles the
independent vertical mode. Transport modes by the size equalities.
-/
theorem family (q : ℕ) (hq : 0<q) (mix : ℝ) (hm : 0<mix) :
    ∃ (A : Calibration q) (E : Tests A mix) (I : Type) (_ : Fintype I)
      (V : Menu (Option I) (fun F => (E F).bits) A.common.queries), Nonempty (Shared I E V) := by
  obtain ⟨A,E,⟨O⟩⟩ := Lax641446.OrdinaryFamily.build q hq mix hm
  obtain ⟨P,B,E',h⟩ := ProgramReduction.matching O
  obtain ⟨V,prim,correct⟩ := Lax641446.PublicMenu.menu E' P B (fun F => (h F).1)
  choose et eo ec h₁ h₂ using correct
  refine ⟨A,E',Modes O,inferInstance,V,⟨fun F => key (et F) (eo F) (ec F),prim,
    fun F => ⟨h₁ F,h₂ F⟩,?_⟩⟩
  intro F G
  apply relabel (et F) (eo F) (ec F) (et G) (eo G) (ec G)
    ((E' F).hit_eq.trans (E' G).hit_eq.symm)
  rw [(E' F).source,(E' G).source]
  exact ScoreTestParameters.equal_targets _ _ O.ar (h F).2.2 (h G).2.2

end
end Lax641446Proofs.CommonMenu
