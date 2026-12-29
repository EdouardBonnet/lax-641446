import Lax641446.TowerCompanion
import Mathlib.Tactic

namespace Lax641446Proofs.TowerCompanion
open Lax641446.TowerCompanion Lax641446.TowerField Lax641446.TowerInfinity
open scoped Classical BigOperators
variable {E : Type} [Field E] {r n : ℕ}

@[simp] theorem same_iff (i j : Index r n) : same i j=true ↔ i=j := by
  simp [same]

private theorem eval_fold (a b : E) (xs : List Term) :
    Term.value a b (xs.foldr Term.add Term.zero)=(xs.map (Term.value a b)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons,Term.value,List.map_cons,List.sum_cons,ih]

theorem product_entry (a b : E) (A B : Entries r n) (i j : Index r n) :
    Term.value a b (product A B i j)=∑ k,Term.value a b (A i k)*Term.value a b (B k j) := by
  rw [product,eval_fold,List.map_ofFn,Fin.sum_ofFn]
  exact finFunctionFinEquiv.symm.sum_comp (fun k : Index r n => Term.value a b (A i k)*Term.value a b (B k j))

def represents (a b : E) (v : Index r n → E) (A : Entries r n) (z : E) : Prop :=
  ∀ j, (∑ i, v i * Term.value a b (A i j))=z*v j

theorem scalar_rep (a b : E) (v : Index r n → E) (c : Term) :
    represents a b v (scalar c) (Term.value a b c) := by
  intro j
  simp [scalar,apply_ite,Term.value,mul_comm]

private theorem plus_rep {a b x y : E} {v : Index r n → E} {A B : Entries r n}
    (ha : represents a b v A x) (hb : represents a b v B y) :
    represents a b v (plus A B) (x+y) := by
  unfold represents at ha hb
  intro j
  simp only [plus,Term.value,mul_add,Finset.sum_add_distrib,ha,hb,add_mul]

theorem product_rep {a b x y : E} {v : Index r n → E} {A B : Entries r n}
    (ha : represents a b v A x) (hb : represents a b v B y) :
    represents a b v (product A B) (x*y) := by
  unfold represents at ha hb
  intro j
  simp only [product_entry,Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,ha,mul_assoc]
  rw [←Finset.mul_sum,hb]

theorem power_rep {a b x : E} {v : Index r n → E} {A : Entries r n}
    (ha : represents a b v A x) (k : ℕ) : represents a b v (power A k) (x^k) := by
  induction k with
  | zero => exact (pow_zero x).symm ▸ scalar_rep a b v .one
  | succ k ih => rw [power,pow_succ]; exact product_rep ih ha

def monomials (y : Fin n → E) (i : Index r n) : E := ∏ k, y k ^ (i k : ℕ)

private def weights (x : E) (v : Index r n → E) (i : Index r (n+1)) : E :=
  x^(i 0 : ℕ)*v (Fin.tail i)

private theorem sum_cons {T : Type} [AddCommMonoid T] (f : Index r (n+1) → T) :
    (∑ i, f i)=∑ k : Fin r,∑ h : Index r n, f (Fin.cons k h) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Fin r)
  rw [←e.sum_comp f,Fintype.sum_prod_type]
  rfl

private theorem slice (x : E) (v f : Index r n → E) (k : Fin r) :
    (∑ i, weights x v i*(if i 0=k then f (Fin.tail i) else 0))=
      x^(k:ℕ)*∑ h,v h*f h := by
  rw [sum_cons]
  simp only [weights,Fin.cons_zero,Fin.tail_cons,mul_ite,mul_zero,mul_assoc,
    Finset.sum_ite_irrel,Finset.sum_const_zero,←Finset.mul_sum]
  simp

private theorem lift_rep {a b z : E} {v : Index r n → E} {A : Entries r n}
    (h : represents a b v A z) (x : E) : represents a b (weights x v) (lift A) z := by
  intro j
  simp only [lift,apply_ite (Term.value a b),Term.value]
  rw [slice x v (fun k => Term.value a b (A k (Fin.tail j))) (j 0),h (Fin.tail j)]
  simp only [weights]
  ring

private theorem companion_rep {a b z x : E} {v : Index r n → E} {B : Entries r n}
    (large : 1<r) (h : represents a b v B z) (root : x^r+x=z) :
    represents a b (weights x v) (companion B) x := by
  intro j
  by_cases room : (j 0).val+1<r
  · let k : Fin r := ⟨(j 0).val+1,room⟩
    have eq (i : Index r (n+1)) : Term.value a b (companion B i j)=
        if i 0=k then (if Fin.tail i=Fin.tail j then 1 else 0) else 0 := by
      simp only [companion,if_pos room,apply_ite (Term.value a b),Term.value,same_iff]
      by_cases head : i 0=k
      · simp [head,k]
      · have ne : (i 0).val≠(j 0).val+1 := fun q => head (Fin.ext q)
        simp [head,ne]
    simp_rw [eq]
    rw [slice x v (fun h => if h=Fin.tail j then 1 else 0) k]
    simp [weights,k,pow_succ,mul_ite,mul_left_comm,mul_assoc]
  · let zero : Fin r := ⟨0,by omega⟩
    let one : Fin r := ⟨1,large⟩
    have eq (i : Index r (n+1)) : Term.value a b (companion B i j)=
        (if i 0=zero then Term.value a b (B (Fin.tail i) (Fin.tail j)) else 0)-
        (if i 0=one then (if Fin.tail i=Fin.tail j then 1 else 0) else 0) := by
      have z : (i 0).val=0 ↔ i 0=zero := (@Fin.ext_iff r (i 0) zero).symm
      have o : (i 0).val=1 ↔ i 0=one := (@Fin.ext_iff r (i 0) one).symm
      simp only [companion,if_neg room,Term.value,apply_ite (Term.value a b),same_iff,z,o,
        ite_and,sub_eq_add_neg]
    simp_rw [eq,mul_sub]
    rw [Finset.sum_sub_distrib,slice x v (fun k => Term.value a b (B k (Fin.tail j))) zero,slice x v (fun h => if h=Fin.tail j then 1 else 0) one,h (Fin.tail j)]
    have last : (j 0).val+1=r := by have := (j 0).isLt; omega
    simp only [zero,one,pow_zero,one_mul,pow_one,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,weights]
    rw [←root,add_mul,add_sub_cancel_right,show x^r=x^(j 0).val*x from (congrArg (x^·) last.symm).trans (pow_succ x (j 0).val)]
    ring

private theorem next_pair {x z : E} (r : ℕ) (large : 1<r) (eq : x^r+x=z) (nz : z≠0) :
    x⁻¹=(x^(r-1)+1)*z⁻¹ ∧ rhs r x=x^(r+1)*z⁻¹ ∧ rhs r x≠0 := by
  have X : x≠0 := by
    intro q; apply nz
    rw [←eq,q,zero_pow (by omega : r≠0),zero_add]
  have factor : (x^(r-1)+1)*x=z := by rw [add_mul,one_mul,←pow_succ,Nat.sub_add_cancel large.le,eq]
  have den : ((x⁻¹)^r+x⁻¹)*x^(r+1)=z := by
    rw [←eq,pow_succ,inv_pow]; field_simp; ring
  have invx : x⁻¹=(x^(r-1)+1)*z⁻¹ := by
    field_simp
    linear_combination -factor
  have den' : (x⁻¹)^r+x⁻¹=z/x^(r+1) := (eq_div_iff (pow_ne_zero _ X)).mpr den
  have out : rhs r x=x^(r+1)*z⁻¹ := by rw [rhs,den',inv_div,div_eq_mul_inv]
  exact ⟨invx,out,out ▸ mul_ne_zero (pow_ne_zero _ X) (inv_ne_zero nz)⟩

private theorem action (r : ℕ) (large : 1<r) (n : ℕ) (y : Fin (n+1) → E)
    (steps : ∀ i : Fin n, (y i.castSucc)^r+y i.castSucc=rhs r (y i.succ))
    (initial : rhs r (y (Fin.last n))≠0) :
    let v := monomials (r:=r) (fun i : Fin n => y i.castSucc)
    let a := rhs r (y (Fin.last n))
    (∀ i : Fin n, represents a a⁻¹ v ((build r n).generator i) (y i.castSucc)) ∧
      represents a a⁻¹ v (build r n).next (rhs r (y 0)) ∧
      represents a a⁻¹ v (build r n).nextInv (rhs r (y 0))⁻¹ ∧ rhs r (y 0)≠0 := by
  induction n with
  | zero =>
    exact ⟨(fun i => Fin.elim0 i),scalar_rep _ _ _ .first,scalar_rep _ _ _ .reciprocal,initial⟩
  | succ n ih =>
    let lower (i : Fin (n+1)) := y i.succ
    let v := monomials (r:=r) (fun i : Fin n => lower i.castSucc)
    let a := rhs r (y (Fin.last (n+1)))
    let z := rhs r (lower 0)
    let x := y 0
    have tailSteps (i : Fin n) : (lower i.castSucc)^r+lower i.castSucc=rhs r (lower i.succ) := by
      simpa only [lower,Fin.castSucc_succ] using steps i.succ
    obtain ⟨gens,forward,back,nz⟩ := ih lower tailSteps initial
    have root : x^r+x=z := steps 0
    obtain ⟨invx,next,nonzero⟩ := next_pair r large root nz
    have wt : monomials (r:=r) (fun i : Fin (n+1) => y i.castSucc)=weights x v := by
      funext u
      rw [monomials,Fin.prod_univ_succ]
      rfl
    let P := build r n
    let Y := companion P.next
    let C := lift P.nextInv
    have hy : represents a a⁻¹ (weights x v) Y x := companion_rep large forward root
    have hc : represents a a⁻¹ (weights x v) C z⁻¹ := lift_rep back x
    have hInv : represents a a⁻¹ (weights x v) (product (plus (power Y (r-1)) (scalar .one)) C) x⁻¹ := by
      rw [invx]
      exact product_rep (plus_rep (power_rep hy _) (scalar_rep _ _ _ .one)) hc
    dsimp only
    rw [wt]
    refine ⟨?_,?_,?_,nonzero⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hy
      · exact lift_rep (gens j) x
    · change represents a a⁻¹ _ (product (power Y (r+1)) C) (rhs r x)
      rw [next]; exact product_rep (power_rep hy _) hc
    · change represents a a⁻¹ _ _ (rhs r x)⁻¹
      rw [rhs,inv_inv]
      exact plus_rep (power_rep hInv r) hInv

theorem value_map {F : Type} [Field F] (f : E →+* F) (a b : E) (t : Term) :
    f (Term.value a b t)=Term.value (f a) (f b) t := by
  induction t <;> simp [Term.value, *]

theorem basis_coordinates {K : Type} [Field K] [Algebra K E]
    (b : Module.Basis (Index r n) K E) (u v : K) (A : Entries r n) (x : E)
    (h : represents (algebraMap K E u) (algebraMap K E v) b A x) (i j : Index r n) :
    b.repr (x*b j) i=Term.value u v (A i j) := by
  let c (k : Index r n) := Term.value u v (A k j)
  have col : ∑ k,c k • b k=x*b j := by
    simp only [c,Algebra.smul_def,value_map]
    simpa only [mul_comm (b _) _] using h j
  rw [←b.equivFun_symm_apply] at col
  rw [←col]
  exact congrFun (b.equivFun.apply_symm_apply c) i

private theorem first_ne {K : Type} [Field K] (r : ℕ) (large : 1<r) :
    rhs r (RatFunc.X : RatFunc K)⁻¹≠0 := by
  let p : Polynomial K := Polynomial.X^r+Polynomial.X
  have np : p≠0 := by
    have d : p.natDegree=r := by
      dsimp only [p]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using large),Polynomial.natDegree_X_pow]
    intro h; simp [h] at d; omega
  have mapped : algebraMap (Polynomial K) (RatFunc K) p=(RatFunc.X : RatFunc K)^r+RatFunc.X := by
    simp [p,RatFunc.algebraMap_X]
  rw [rhs,inv_inv,←mapped]
  exact inv_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr np)

/--
---
conclusion: Lax641446.TowerCompanion.matrices
---
A lifted matrix preserves the exponent of the newest variable. Its
companion increases that exponent until the defining relation replaces
the rth power by the previous right side minus the generator. If
x^r+x=b is nonzero, the reciprocal of x is (x^(r-1)+1)/b and its
next right side is x^(r+1)/b. Thus both companion inputs propagate
through the tower. The columns in the global monomial basis are unique.
-/
theorem matrices {K : Type} [Field K] (r : ℕ) (large : 1<r) (n : ℕ) (L : Level K r n) :
    let b := rhs r (RatFunc.X : RatFunc K)⁻¹
    ∀ (l : Fin n) (i j : Index r n), L.basis.repr (L.x l.castSucc * L.basis j) i =
      Term.value b b⁻¹ ((build r n).generator l i j) := by
  let b := rhs r (RatFunc.X : RatFunc K)⁻¹
  let φ := algebraMap (RatFunc K) L.F
  have start : rhs r (L.x (Fin.last n))=φ b := by simp [b,φ,L.initial,rhs]
  have nz : rhs r (L.x (Fin.last n))≠0 := start ▸ ((map_ne_zero_iff _ φ.injective).mpr (first_ne r large))
  have hs := (action r large n L.x L.equations nz).1
  let v := monomials (r:=r) (fun h : Fin n => L.x h.castSucc)
  have base (u : Index r n) : v u=L.basis u := (L.monomials u).symm
  dsimp only
  intro l i j
  apply basis_coordinates L.basis b b⁻¹ _ _ _ i j
  intro u
  have eq := hs l u
  change (∑ k, v k*Term.value (rhs r (L.x (Fin.last n))) (rhs r (L.x (Fin.last n)))⁻¹
    ((build r n).generator l k u))=L.x l.castSucc*v u at eq
  simpa only [base,start,map_inv₀] using eq

end Lax641446Proofs.TowerCompanion
