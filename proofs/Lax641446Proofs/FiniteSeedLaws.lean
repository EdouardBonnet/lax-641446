import Lax641446.FiniteSeedLaws
import Lax641446Proofs.PrefixLaws
import Mathlib.Tactic

namespace Lax641446Proofs.FiniteSeedLaws
open Lax641446.FiniteSeedLaws Lax641446.ExteriorSelection Lax641446.PrimitiveFamily Lax641446.PrefixLaws
open Lax641446.FourCalibration
open scoped Classical
noncomputable section

theorem rational_uniform (Z : Type) [Fintype Z] (h : Nonempty Z) : RationalLaw (uniform Z h) := fun _ =>
  rationalField.div_mem rationalField.one_mem (natCast_mem rationalField _)

theorem rational_joint {A B : Type} [Fintype A] [Fintype B] {P : Law A} {Q : Law B}
    (hp : RationalLaw P) (hq : RationalLaw Q) : RationalLaw (joint P Q) :=
  fun x => rationalField.mul_mem (hp x.1) (hq x.2)

theorem rational_map {A B : Type} [Fintype A] [Fintype B] {P : Law A} (hp : RationalLaw P)
    (f : A → B) : RationalLaw (mapLaw P f) := by
  intro z
  apply rationalField.sum_mem
  intro a _
  split <;> first | exact hp _ | exact rationalField.zero_mem

/--
---
conclusion: Lax641446.FiniteSeedLaws.bit_laws
---
The four-point public law uses independent uniform times and positions
and one direction. The line test uses one uniform position and one
direction. Mapping these rational weights preserves rationality, and
the binary ordinary tests retain their given field-test seed weights.
-/
theorem bit_laws {b : ℕ} (D : BitSystem b) (h : Input D) :
    RationalLaw D.four.law ∧ ∀ i, RationalLaw (D.test i).law := by
  constructor
  · exact rational_map (rational_joint (rational_joint (rational_uniform _ _) h.directions) (rational_uniform _ _)) _
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact rational_map (rational_joint (rational_uniform _ _) h.directions) _
    · exact h.ordinary i

/--
---
conclusion: Lax641446.FiniteSeedLaws.multiplicities
---
Take the product of all rational denominators. Each denominator divides
this product, so multiplying the nonnegative numerator by the quotient
gives an integer count. Summing the given probability law shows the
counts sum to the common denominator.
-/
theorem multiplicities {Z : Type} [Fintype Z] (P : Law Z) (h : RationalLaw P) :
    ∃ d : ℕ, 0<d ∧ ∃ counts : Z → ℕ, (∑ z, counts z)=d ∧ ∀ z, P.weight z=(counts z:ℝ)/d := by
  choose q hq using fun z => RingHom.mem_fieldRange.mp (h z)
  have value (z) : ((q z:ℚ):ℝ)=P.weight z := hq z
  have nonnegative z : 0≤q z := by exact_mod_cast (show (0:ℝ)≤(q z:ℝ) by rw [value]; exact P.nonnegative _)
  let d := ∏ z, (q z).den
  have hd : 0<d := Finset.prod_pos fun z _ => (q z).den_pos
  have divides (z : Z) : (q z).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ z)
  let counts (z : Z) := (q z).num.toNat * (d/(q z).den)
  have weights (z : Z) : P.weight z=(counts z:ℝ)/d := by
    rw [←value]
    have repr := congrArg (fun a : ℚ => (a:ℝ)) (q z).num_div_den
    push_cast at repr
    rw [←repr]
    have hn : (0:ℤ)≤(q z).num := Rat.num_nonneg.mpr (nonnegative z)
    have eq : ((d/(q z).den:ℕ):ℝ)*(q z).den=(d:ℝ) := by exact_mod_cast Nat.div_mul_cancel (divides z)
    have coeff : (((q z).num.toNat:ℕ):ℝ)=((q z).num:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
    dsimp only [counts]
    rw [Nat.cast_mul,coeff]
    apply (div_eq_div_iff (by exact_mod_cast (q z).den_ne_zero) (by exact_mod_cast hd.ne')).mpr
    rw [←eq]; ring
  refine ⟨d,hd,counts,?_,weights⟩
  have total := P.total
  simp_rw [weights] at total
  rw [←Finset.sum_div] at total
  have eq := (div_eq_iff (by exact_mod_cast hd.ne' : (d:ℝ)≠0)).mp total
  exact_mod_cast (by simpa only [one_mul] using eq : (∑ z, (counts z:ℝ))=d)

/--
---
conclusion: Lax641446.FiniteSeedLaws.uniform_seed
---
Number the pairs consisting of an output and one of its copies. The
first projection has exactly the specified number of preimages at
each output. Averaging that projection under the uniform seed recovers
the given law exactly.
-/
theorem uniform_seed {Z : Type} [Fintype Z] (P : Law Z) (d : ℕ) (hd : 0<d)
    (counts : Z → ℕ) (total : (∑ z, counts z)=d) (weights : ∀ z, P.weight z=(counts z:ℝ)/d) :
    ∃ draw : Fin d → Z, mapLaw (Lax641446.FourCalibration.uniform (Fin d) ⟨⟨0,hd⟩⟩) draw=P := by
  let E := (z : Z) × Fin (counts z)
  have card : Fintype.card E=d := by simpa [E] using total
  let e : E ≃ Fin d := (Fintype.equivFin E).trans (finCongr card)
  refine ⟨fun i => (e.symm i).1,?_⟩
  have eq : (mapLaw (uniform (Fin d) ⟨⟨0,hd⟩⟩) (fun i => (e.symm i).1)).weight=P.weight := by
    funext z
    rw [weights]
    change (∑ i : Fin d, if (e.symm i).1=z then 1/(Fintype.card (Fin d):ℝ) else 0)=_
    rw [e.symm.sum_comp (fun x : E => if x.1=z then 1/(Fintype.card (Fin d):ℝ) else 0)]
    rw [Fintype.sum_sigma]
    simp [div_eq_mul_inv,Finset.sum_ite_eq',nsmul_eq_mul]
  have ext {X Y : Law Z} (h : X.weight=Y.weight) : X=Y := by cases X; cases Y; congr
  exact ext eq

end
end Lax641446Proofs.FiniteSeedLaws
