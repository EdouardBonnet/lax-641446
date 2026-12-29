import Lax641446.TowerEvaluationCode
import Mathlib.Tactic

namespace Lax641446Proofs.TowerEvaluationCode
open Module Polynomial Lax641446.TowerField Lax641446.TowerGlobalSpace Lax641446.TowerGroundSpace Lax641446.TowerZeroCount
open Lax641446.TowerSectionMap Lax641446.TowerPoleBounds Lax641446.TowerLocalBasis Lax641446.TowerIntegral
open Lax641446.EvaluationPencil
open scoped Classical BigOperators
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [CharP F 2] [Field k] [Algebra F k]

private theorem constant_coefficient (z : PowerSeries k) : (incl k z).coeff 0=z.constantCoeff := by
  change ((z:LaurentSeries k).coeff (0:ℕ))=_
  rw [LaurentSeries.coeff_coe_powerSeries,PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem residue_add {s n : ℕ} {L : Level k (2^s) n} (D : Atlas F s n L) (x y : L.F) (j) :
    residue D (x+y) j=residue D x j+residue D y j := by simp only [residue,map_add,HahnSeries.coeff_add]

private theorem residue_mul {s n : ℕ} {L : Level k (2^s) n} (D : Atlas F s n L) (d e : ℕ) (x y : L.F)
    (hx : allowed L d x) (hy : allowed L e y) (j) : residue D (x*y) j=residue D x j*residue D y j := by
  obtain ⟨a,ha⟩ := Lax641446.TowerZeroCount.regular D d x hx j
  obtain ⟨b,hb⟩ := Lax641446.TowerZeroCount.regular D e y hy j
  unfold residue
  rw [map_mul,←ha,←hb,←map_mul (incl k),constant_coefficient,constant_coefficient,
    constant_coefficient,map_mul]

private theorem residue_constant {s n : ℕ} {L : Level k (2^s) n} (D : Atlas F s n L) (a : F) (j) :
    residue D (constants F L a) j=algebraMap F k a := by
  change (D.branch j (algebraMap (RatFunc k) L.F (algebraMap k (RatFunc k) (algebraMap F k a)))).coeff 0=_
  rw [D.scalars]
  change (place k (some (algebraMap F k j.1.val)) (algebraMap k (RatFunc k) (algebraMap F k a))).coeff 0=_
  rw [Lax641446.TowerLocalBasis.constants,constant_coefficient,PowerSeries.constantCoeff_C]

omit [Fintype F] [CharP F 2] in
private theorem certificate {m : ℕ} (base word : Fin m → F) (rate : ℝ)
    (upper : ((Finset.univ.filter (fun i => word i=0)).card:ℝ)≤rate*m) :
    ∃ p : Polynomial F, p≠0 ∧ (p.natDegree:ℝ)≤rate*m ∧ ∀ a : F,
      ((Finset.univ.filter (fun i => word i=0)).val.map base).count a≤p.rootMultiplicity a := by
  let vals := (Finset.univ.filter (fun i => word i=0)).val.map base
  let p : Polynomial F := (vals.map (fun b => X-C b)).prod
  refine ⟨p,(monic_multisetProd_X_sub_C vals).ne_zero,?_,fun a => ?_⟩
  · rw [show p.natDegree=vals.card from natDegree_multiset_prod_X_sub_C_eq_card _]
    rw [show vals.card=(Finset.univ.filter (fun i => word i=0)).card from Multiset.card_map _ _]
    exact upper
  · rw [←Polynomial.count_roots,show p.roots=vals from roots_multiset_prod_X_sub_C _]

theorem numbered [CharP k 2] [IsAlgClosed k] (s : ℕ) (positive : 0<s) (size : Fintype.card F=(2^s)^2)
    (n : ℕ) (L : Level k (2^s) n) (liftable : AllowsEvaluation L) (D : Atlas F s n L) (H : ℕ)
    (W : Submodule F (Fin (length ((2^s)^n) (fixed k (2^s)) H) → F))
    (domain : ∀ x, x∈W ↔ allowed L (2^s+1) (groundValue F L (fixed k (2^s)) H x))
    (room : 2^s+1<Fintype.card F-2^s) (rate : ℝ) (budget : 2*((2^s:ℕ)+1:ℕ)≤rate*(Fintype.card F-2^s:ℕ))
    {m : ℕ} (num : Positions F s n ≃ Fin m) :
    ∃ C : Submodule F (Fin m → F), Module.finrank F C=Module.finrank F W ∧
      NormControl C rate ∧ ∀ f, f∈C ↔ ∃ x∈W, ∀ j : Positions F s n,
        algebraMap F k (f (num j))=residue D (groundValue F L (fixed k (2^s)) H x) j := by
  let r := 2^s
  let N := r^n
  let d := r+1
  let A := fixed k r
  let I := Positions F s n
  let ι := algebraMap F k
  let := (constants F L).toAlgebra
  obtain ⟨φ,faithful,formula⟩ := Lax641446.TowerSectionMap.linear F L A H
  let f := φ.comp W.subtype
  have fb (w : W) : allowed L d (f w) := (formula w).symm ▸ (domain w).mp w.property
  have exists_v (w : W) (i : Fin m) : residue D (f w) (num.symm i)∈Set.range ι := by
    change residue D (φ w.val) _∈_; rw [formula]
    exact Lax641446.TowerGroundResidue.rational s positive size n L D H w.val _
  choose val hv using exists_v
  have zero_c (j : I) : residue D 0 j=0 := by simp [residue]
  have cst (a : F) : allowed L 0 (constants F L a) := (Lax641446.TowerPoleBounds.arithmetic L).1 0 (ι a)
  let E : W →ₗ[F] (Fin m → F) := {
    toFun := val
    map_add' := by
      intro x y; funext i; apply ι.injective
      change ι (val (x+y) i)=ι (val x i+val y i)
      rw [map_add ι,hv,hv,hv,map_add f,residue_add]
    map_smul' := by
      intro a x; funext i; apply ι.injective
      change ι (val (a • x) i)=ι (a*val x i)
      rw [map_mul ι,hv,hv,map_smul,Algebra.smul_def]
      exact (residue_mul D 0 d _ _ (cst a) (fb x) _).trans (congrArg (·*residue D (f x) _) (residue_constant D a _)) }
  have count : m=(Fintype.card F-r)*N := by
    rw [show m=Fintype.card I from (Fintype.card_fin m).symm.trans (Fintype.card_congr num.symm)]
    change Fintype.card (Lax641446.TowerRationalFiber.Bases F s × (Fin n → Fin r))=_
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      (Lax641446.TowerPoints.split F s positive size).1]
  have cap : d*N<m := by rw [count]; exact Nat.mul_lt_mul_of_pos_right room (by dsimp [N,r]; positivity)
  have injective : Function.Injective E := by
    apply (injective_iff_map_eq_zero E).mpr
    intro w eq
    by_contra neg
    have nz : f w≠0 := fun h => neg (Subtype.ext (faithful (h.trans φ.map_zero.symm)))
    have all (j : I) : residue D (f w) j=0 := by
      have e := hv w (num j)
      rw [num.symm_apply_apply] at e
      rw [←e,show val w (num j)=0 from congrFun eq _,map_zero]
    have z := Lax641446.TowerZeroCount.zeros s positive n L liftable D d (f w) nz (fb w)
    have every : (Finset.univ.filter (fun j => residue D (f w) j=0))=Finset.univ :=
      Finset.filter_true_of_mem fun j _ => all j
    rw [every,Finset.card_univ] at z
    exact cap.not_ge ((show m=Fintype.card I from (Fintype.card_fin m).symm.trans (Fintype.card_congr num.symm)).le.trans z)
  let C := LinearMap.range E
  refine ⟨C,(LinearEquiv.ofInjective E injective).finrank_eq.symm,?_,?_⟩
  · let base (i : Fin m) : F := (num.symm i).1
    refine ⟨base,fun word hg nz => ?_⟩
    let liftWord (g : Fin m → F) := ∃ y : L.F, allowed L (d+d) y ∧ ∀ i, ι (g i)=residue D y (num.symm i)
    have closed : ∀ z∈squareSpace C, liftWord z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem v hv' =>
        obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := hv'
        exact ⟨f a*f b,(Lax641446.TowerPoleBounds.arithmetic L).2.2 d d _ _ (fb a) (fb b),fun i => by
          change ι (val a i*val b i)=_; rw [map_mul,hv,hv,residue_mul D d d _ _ (fb a) (fb b)]⟩
      | zero => exact ⟨0,by simpa using (Lax641446.TowerPoleBounds.arithmetic L).1 (d+d) 0,fun i => by simp [zero_c]⟩
      | add a b _ _ ha hb =>
        obtain ⟨x,hx,ex⟩ := ha; obtain ⟨y,hy,ey⟩ := hb
        exact ⟨x+y,(Lax641446.TowerPoleBounds.arithmetic L).2.1 _ _ _ hx hy,fun i => by
          simp only [Pi.add_apply,map_add,ex,ey,residue_add]⟩
      | smul c a _ h =>
        obtain ⟨y,hy,ey⟩ := h
        exact ⟨constants F L c*y,by simpa using (Lax641446.TowerPoleBounds.arithmetic L).2.2 0 (d+d) _ _ (cst c) hy,
          fun i => by
            simp only [Pi.smul_apply,smul_eq_mul,map_mul,ey,residue_mul D 0 (d+d) _ _ (cst c) hy,residue_constant]
            rfl⟩
    obtain ⟨y,hy,eq⟩ := closed word hg
    have yn : y≠0 := by
      intro h; apply nz; funext i; apply ι.injective
      change ι (word i)=ι 0
      rw [eq,h,zero_c,map_zero]
    have bound := Lax641446.TowerZeroCount.zeros s positive n L liftable D (d+d) y yn hy
    have transfer : (Finset.univ.filter (fun i => word i=0)).card=(Finset.univ.filter (fun j => residue D y j=0)).card := by
      simp only [Finset.card_filter]
      apply Fintype.sum_equiv num.symm
      intro i
      have zeros : word i=0 ↔ residue D y (num.symm i)=0 := (map_eq_zero_iff ι ι.injective).symm.trans (by rw [eq])
      simp only [zeros]
    apply certificate base word rate
    have bnd : ((Finset.univ.filter (fun i => word i=0)).card:ℝ)≤(d+d)*N := by exact_mod_cast transfer.le.trans bound
    apply bnd.trans
    rw [count,Nat.cast_mul]
    have b : (d+d:ℝ)≤rate*(Fintype.card F-r:ℕ) := by
      dsimp only [d,r]; push_cast at budget ⊢; linarith
    nlinarith [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg N : (0:ℝ)≤N)]
  · intro g
    constructor
    · rintro ⟨w,rfl⟩; refine ⟨w.val,w.property,fun j => ?_⟩
      have e := hv w (num j); rw [num.symm_apply_apply] at e
      exact e.trans (congrArg (fun z => residue D z j) (formula w))
    · rintro ⟨x,hx,e⟩
      let w : W := ⟨x,hx⟩
      refine ⟨w,?_⟩; funext i; apply ι.injective
      change ι (val w i)=ι (g i)
      rw [hv,show f w=groundValue F L A H x from formula x,←e,num.apply_symm_apply]

/--
---
conclusion: Lax641446.TowerEvaluationCode.build
---
Take the finite-field residues of each section in the allowed coefficient
space. A section in the kernel would vanish at every position, exceeding
its pole allowance times the tower degree. In the product span, lift each
generator to a product of sections and extend through sums and ground
scalar multiples. Count the zeros of this lift and multiply the linear
base factors of all its zero positions to obtain the polynomial certificate.
-/
theorem build [CharP k 2] [IsAlgClosed k] (s : ℕ) (positive : 0<s) (size : Fintype.card F=(2^s)^2)
    (n : ℕ) (L : Level k (2^s) n) (liftable : AllowsEvaluation L) (D : Atlas F s n L) (H : ℕ)
    (W : Submodule F (Fin (length ((2^s)^n) (fixed k (2^s)) H) → F))
    (domain : ∀ x, x∈W ↔ allowed L (2^s+1) (groundValue F L (fixed k (2^s)) H x))
    (room : 2^s+1<Fintype.card F-2^s) (rate : ℝ) (budget : 2*((2^s:ℕ)+1:ℕ)≤rate*(Fintype.card F-2^s:ℕ)) :
    let I := Positions F s n
    ∃ C : Submodule F (Fin (Fintype.card I) → F), Module.finrank F C=Module.finrank F W ∧
      NormControl C rate ∧ ∀ f, f∈C ↔ ∃ x∈W, ∀ j : I,
        algebraMap F k (f (Fintype.equivFin I j))=residue D (groundValue F L (fixed k (2^s)) H x) j := by
  exact numbered s positive size n L liftable D H W domain room rate budget (Fintype.equivFin _)

end
end Lax641446Proofs.TowerEvaluationCode
