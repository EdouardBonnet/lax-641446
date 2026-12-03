import Lax641446.TowerZeroBranches
import Mathlib.Tactic

namespace Lax641446Proofs.TowerZeroBranches
open Lax641446.TowerIntegral Lax641446.TowerInfinity Lax641446.TowerPlaces Lax641446.TowerZeroBranches
open scoped Classical
noncomputable section
variable {K : Type} [Field K]

private inductive Small (K : Type) [Field K] (r : ℕ) : PowerSeries K → Prop where
  | base : Small K r PowerSeries.X
  | next {u w : PowerSeries K} (previous : Small K r u) (at_zero : w.constantCoeff=0) (nonzero : w≠0)
      (equation : (incl K w)^r+incl K w=rhs r (incl K u)) : Small K r w

private theorem small_data {r : ℕ} {x : PowerSeries K} (history : Small K r x) : x.constantCoeff=0 ∧ x≠0 := by
  cases history with
  | base => exact ⟨PowerSeries.constantCoeff_X,PowerSeries.X_ne_zero⟩
  | next _ hz hn _ => exact ⟨hz,hn⟩

private theorem shifted [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s)
    (y g : LaurentSeries K) (part : samePart (rhs (2^s) y) (g^(2^s)+g)) :
    ∃ w : Fin (2^s) ↪ LaurentSeries K,
      (∀ i, (w i)^(2^s)+w i=rhs (2^s) y) ∧ ∀ i, samePart (w i) g := by
  obtain ⟨b,hb⟩ := part
  obtain ⟨u,hu⟩ := Lax641446.TowerSeries.split s positive b
  let f (i : Fin (2^s)) := g+incl K (u i)
  have inj : Function.Injective f := fun _ _ h => u.injective (IsFractionRing.injective (PowerSeries K)
    (LaurentSeries K) (add_left_cancel h))
  have : CharP (PowerSeries K) 2 := charP_of_injective_ringHom (f:=PowerSeries.C) PowerSeries.C_injective 2
  have : CharP (LaurentSeries K) 2 := IsFractionRing.charP_of_isFractionRing (PowerSeries K) 2
  refine ⟨⟨f,inj⟩,fun i => ?_,fun i => ⟨u i,rfl⟩⟩
  have sol := congrArg (incl K) ((hu (u i)).mpr ⟨i,rfl⟩)
  change (g+incl K (u i))^(2^s)+(g+incl K (u i))=_
  rw [add_pow_char_pow,hb,←sol,map_add,map_pow]
  ring

private theorem last_pole (r : ℕ) (large : 1<r) (c : K) (cn : c≠0) (y : LaurentSeries K)
    (part : samePart y (constant c/incl K PowerSeries.X)) : (rhs r y).order= -1 := by
  obtain ⟨h,hy⟩ := part
  let X : PowerSeries K := PowerSeries.X
  let U := PowerSeries.C c+X*h
  have unit : IsUnit U := PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa [U,X] using cn.isUnit)
  let v := unit.unit
  let u := X*(↑(v⁻¹):PowerSeries K)
  have un : u≠0 := mul_ne_zero PowerSeries.X_ne_zero (v⁻¹).ne_zero
  have uz : u.constantCoeff=0 := by simp [u,X]
  have uo : u.order=1 := by rw [show u=X*(↑(v⁻¹):PowerSeries K) by rfl,PowerSeries.order_mul,PowerSeries.order_zero_of_unit (v⁻¹).isUnit,add_zero]; exact PowerSeries.order_X
  have xn : incl K X≠0 := (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries K) (LaurentSeries K))).mpr PowerSeries.X_ne_zero
  have eq : y=incl K U/incl K X := by
    rw [hy]; simp only [U,constant,map_add,map_mul]; dsimp only [X] at xn ⊢; field_simp
  have vu : incl K (↑(v⁻¹):PowerSeries K)=(incl K U)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←unit.unit_spec,←map_mul,Units.inv_mul,map_one]
  have yi : y⁻¹=incl K u := by rw [eq,inv_div,show u=X*(↑(v⁻¹):PowerSeries K) by rfl,map_mul,vu,div_eq_mul_inv]
  obtain ⟨_,_,_,_,so,_⟩ := Lax641446.TowerPlaces.small r large u uz un
  have ord : (incl K (u^r+u)).order=1 := Lax641446.TowerNorm.regular _ 1 (so.trans uo)
  have nz : incl K (u^r+u)≠0 := fun h => by simp [h] at ord
  have sum := HahnSeries.order_mul nz (inv_ne_zero nz)
  rw [mul_inv_cancel₀ nz,HahnSeries.order_one,ord] at sum
  rw [rhs,yi,←map_pow,←map_add]; omega

private theorem descent [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (c : K) (cn : c≠0) (cf : c^(2^s)=c)
    (n : ℕ) {u : PowerSeries K} (history : Small K (2^s) u) (y : LaurentSeries K)
    (part : samePart y (constant c/incl K u)) : Nonempty (Branches K (2^s) n y) := by
  induction n generalizing u y with
  | zero => exact ⟨.stop _⟩
  | succ n ih =>
    have large : 1<2^s := one_lt_pow₀ (by decide) positive.ne'
    cases history with
    | base => exact ⟨.ramify _ _ (last_pole _ large c cn y part)⟩
    | @next v u prev uz un eq =>
      let g := constant c/incl K v
      have shift := Lax641446.TowerPlaces.descend (2^s) large c cn cf u uz un y (incl K v) part eq
      obtain ⟨w,hw,parts⟩ := shifted s positive y g shift
      exact ⟨.split w hw (fun i => (ih prev (w i) (parts i)).some)⟩

private theorem first_shift [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    {u : PowerSeries K} (history : Small K (2^s) u) (a : K) (an : a≠0) (af : a^(2^s)=a)
    (e : PowerSeries K) (ez : e.constantCoeff=0) (en : e≠0)
    (step : (incl K e)^(2^s)+incl K e=rhs (2^s) (incl K u)) :
    Nonempty (Branches K (2^s) n (constant a+incl K e)) := by
  cases n with
  | zero => exact ⟨.stop _⟩
  | succ n =>
    have shift := Lax641446.TowerPlaces.first s positive a af e ez en (incl K u) step
    obtain ⟨w,hw,parts⟩ := shifted s positive _ _ shift
    have fixed : (a^2)^(2^s)=a^2 := by rw [pow_right_comm,af]
    exact ⟨.split w hw (fun i => (descent s positive (a^2) (pow_ne_zero _ an) fixed n history _ (parts i)).some)⟩

private theorem over_small [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (x : PowerSeries K) (history : Small K (2^s) x) : Nonempty (Branches K (2^s) n (incl K x)) := by
  induction n generalizing x with
  | zero => exact ⟨.stop _⟩
  | succ n ih =>
    let r := 2^s
    let J := incl K
    have large : 1<r := one_lt_pow₀ (by decide) positive.ne'
    have ⟨xz,xn⟩ := small_data history
    obtain ⟨b,_,eq,bo,_,_⟩ := Lax641446.TowerPlaces.small r large x xz xn
    have fin := PowerSeries.order_eq_top.not.mpr xn
    have m : x.order=(x.order.toNat:ℕ) := (ENat.natCast_toNat_eq_self.mpr fin).symm
    have pos : 0<x.order.toNat := by
      by_contra! z
      have iz := Nat.eq_zero_of_le_zero z
      exact (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mpr xz) (by rw [m,iz]; rfl)
    have ob : b.order=(r*x.order.toNat:ℕ) := by rw [bo]; rw [m,nsmul_eq_mul]; simp
    have bz : b.constantCoeff=0 := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp
      (by rw [ob]; exact_mod_cast (Nat.mul_pos (by omega : 0<r) pos).ne')
    have bn : b≠0 := PowerSeries.order_eq_top.not.mp (by rw [ob]; exact ENat.natCast_ne_top _)
    obtain ⟨w,hw⟩ := Lax641446.TowerSeries.split s positive b
    let roots : Fin r ↪ LaurentSeries K := w.trans ⟨J,IsFractionRing.injective (PowerSeries K) (LaurentSeries K)⟩
    have sol (i) : (w i)^r+w i=b := (hw (w i)).mpr ⟨i,rfl⟩
    have rel (i) : (roots i)^r+roots i=rhs r (J x) := by
      change (J (w i))^r+J (w i)=_; rw [←map_pow,←map_add,sol,eq]
    refine ⟨.split roots rel (fun i => Nonempty.some ?_)⟩
    let a := (w i).constantCoeff
    have azb : a^r+a=b.constantCoeff := by simpa only [a,map_pow,map_add] using congrArg PowerSeries.constantCoeff (sol i)
    have az : a^r+a=0 := azb.trans bz
    have af : a^r=a := (add_eq_zero_iff_eq_neg.mp az).trans (CharTwo.neg_eq a)
    have wn : w i≠0 := by intro h; apply bn; rw [←sol i,h,zero_pow (by omega : r≠0),add_zero]
    by_cases h : a=0
    · exact ih (w i) (.next history h wn (rel i))
    let e := w i-PowerSeries.C a
    have ez : e.constantCoeff=0 := by simp [e,a]
    have decomposition : w i=PowerSeries.C a+e := by dsimp only [e]; ring
    have : CharP (PowerSeries K) 2 := charP_of_injective_ringHom (f:=PowerSeries.C) PowerSeries.C_injective 2
    have fixedC : (PowerSeries.C a)^r=PowerSeries.C a := by rw [←map_pow,af]
    have esol : e^r+e=b := by
      have add : (PowerSeries.C a+e)^r=(PowerSeries.C a)^r+e^r := add_pow_char_pow _ _ 2 s
      have cur := sol i
      nth_rw 1 [decomposition] at cur
      rw [add,fixedC,decomposition] at cur
      linear_combination cur - CharTwo.add_self_eq_zero (PowerSeries.C a)
    have en : e≠0 := by intro h0; apply bn; rw [←esol,h0,zero_pow (by omega : r≠0),add_zero]
    have erel : (incl K e)^r+incl K e=rhs r (incl K x) := by rw [←map_pow,←map_add,esol,eq]
    have id : roots i=constant a+incl K e := by change J (w i)=_; rw [decomposition,map_add]; rfl
    rw [id]
    exact first_shift s positive n history a h af e ez en erel

/--
---
conclusion: Lax641446.TowerZeroBranches.at_zero
---
While all residues are zero, each additive equation splits with
integral roots. A first nonzero residue determines the shift for the
next split. Each further shift moves one position back through the
earlier zero residues. At the original uniformizer the shift is a
simple pole, so the remaining equations follow the ramified branch.
-/
theorem at_zero {K : Type} [Field K] [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ) :
    Nonempty (Branches K (2^s) n (incl K PowerSeries.X)) :=
  over_small s positive n _ .base

end
end Lax641446Proofs.TowerZeroBranches
