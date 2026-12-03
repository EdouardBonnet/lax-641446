import Lax641446.MatrixBankMaps
import Lax641446Proofs.BlockLayout
import Mathlib.Tactic

namespace Lax641446Proofs.MatrixBankMaps
open Lax641446.MatrixBankMaps Lax641446.MatrixVerifier Lax641446.BlockLayout Lax641446.RankWalk Lax641446.BankAffinity
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K] {d m : ℕ} (u : Fin m → Vec K d)

/--
---
conclusion: Lax641446.MatrixBankMaps.bank_equiv
---
Reading the entries of the designated actual bank recovers every input
block. Restriction to the range is therefore a linear equivalence.
-/
theorem bank_equiv (r : Bool) : ∃ E : AddressBlocks u ≃ₗ[K] LinearMap.range (insertion u r),
    ∀ X, (E X : G u) = put u r X := by
  have inj : Function.Injective (insertion u r) := by
    intro X Y e
    funext i j
    have h := congrFun (congrFun e (tag r i)) (tag r j)
    simpa [insertion,put,tag] using h
  exact ⟨LinearEquiv.ofInjective _ inj,fun _ => rfl⟩

variable (std : ∀ i, ∃ j, u j=Pi.single i 1)

private def crossBlock (A h : AddressBlocks u) (i j : Fin 3) : span u :=
  if i=j then diagBlock u std (fun k => 2*(A i i).val k k*(h i i).val k k-(h i i).val k k) else 0

private lemma off_eval (A h : AddressBlocks u) (t : K) :
    offBlocks u std (A+t • h)=offBlocks u std A+t • offBlocks u std h := by
  funext i j; apply Subtype.ext; funext a b
  by_cases e : i=j <;> by_cases f : a=b <;> simp_all [offBlocks,Lax641446Proofs.BlockLayout.diagBlock_val,diag]

private lemma minus_eval (A h : AddressBlocks u) (t : K) :
    diagonalBlocks u std (fun x => x-1) (A+t • h) =
      diagonalBlocks u std (fun x => x-1) A+t • diagonalBlocks u std (fun x => x) h := by
  funext i j; apply Subtype.ext; funext a b
  by_cases e : i=j <;> by_cases f : a=b <;> simp_all [diagonalBlocks,Lax641446Proofs.BlockLayout.diagBlock_val,diag]; ring

private lemma bool_eval (A h : AddressBlocks u) (t : K) :
    diagonalBlocks u std (fun x => x^2-x) (A+t • h) =
      diagonalBlocks u std (fun x => x^2-x) A+t • crossBlock u std A h+
      t^2 • diagonalBlocks u std (fun x => x^2) h := by
  funext i j; apply Subtype.ext; funext a b
  by_cases e : i=j <;> by_cases f : a=b <;> simp_all [diagonalBlocks,crossBlock,Lax641446Proofs.BlockLayout.diagBlock_val,diag]; ring

private lemma poly1 (a b : K) : ∃ p : Polynomial K, p.natDegree ≤ 1 ∧ ∀ t, p.eval t=a+t*b := by
  let p := Polynomial.C a+Polynomial.C b*Polynomial.X
  refine ⟨p,(Polynomial.natDegree_add_le ..).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le ..).trans Polynomial.natDegree_X_le)),?_⟩
  intro t; simp only [p,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]; ring

/--
---
conclusion: Lax641446.MatrixBankMaps.degrees
---
On a fixed line the off-diagonal and diagonal-minus-one shifts have a
constant and a linear coefficient. Expand the Booleanity shift entrywise
to obtain constant, linear, and quadratic bank blocks. Applying a linear
functional to these coefficients gives the required field polynomial.
-/
theorem degrees (H : Finset (G u)) (l : AddressBlocks u →ₗ[K] K) :
    Along H 1 (fun A => l (offBlocks u std (addressData u A))) ∧
    Along H 1 (fun A => l (diagonalBlocks u std (fun x => x-1) (addressData u A))) ∧
    Along H 2 (fun A => l (diagonalBlocks u std (fun x => x^2-x) (addressData u A))) := by
  have lin (A h : G u) (t : K) : addressData u (A+t • h)=addressData u A+t • addressData u h := rfl
  refine ⟨?_,?_,?_⟩ <;> intro A h _
  · obtain ⟨p,hp,eq⟩ := poly1 (l (offBlocks u std (addressData u A))) (l (offBlocks u std (addressData u h)))
    exact ⟨p,hp,fun t => by dsimp only; rw [eq,lin,off_eval,map_add,map_smul,smul_eq_mul]⟩
  · obtain ⟨p,hp,eq⟩ := poly1 (l (diagonalBlocks u std (fun x => x-1) (addressData u A))) (l (diagonalBlocks u std (fun x => x) (addressData u h)))
    exact ⟨p,hp,fun t => by dsimp only; rw [eq,lin,minus_eval,map_add,map_smul,smul_eq_mul]⟩
  · let a := l (diagonalBlocks u std (fun x => x^2-x) (addressData u A))
    let b := l (crossBlock u std (addressData u A) (addressData u h))
    let c := l (diagonalBlocks u std (fun x => x^2) (addressData u h))
    obtain ⟨p,hp,eq⟩ := poly1 a b
    refine ⟨p+Polynomial.C c*Polynomial.X^2,(Polynomial.natDegree_add_le ..).trans (max_le (hp.trans (by decide)) ((Polynomial.natDegree_C_mul_le ..).trans (by simp))),?_⟩
    intro t; simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,eq,lin,bool_eval,map_add,map_smul,smul_eq_mul]
    change a+t*b+c*t^2=a+t*b+t^2*c; ring

end
end Lax641446Proofs.MatrixBankMaps
