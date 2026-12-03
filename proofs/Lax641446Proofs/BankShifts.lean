import Lax641446.BankShifts
import Lax641446Proofs.BankAffinity
import Mathlib.Tactic

namespace Lax641446Proofs.BankShifts
open Lax641446.BankAffinity Lax641446.BankShifts Lax641446Proofs.BankAffinity
open scoped BigOperators Classical
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem along_sum {I : Type} [Fintype I] {H : Finset V} {d : ℕ} {f : I → V → K} (lines : ∀ i, Along H d (f i)) :
    Along H d (fun x => ∑ i, f i x) := by
  intro x h hh
  have each := fun i => lines i x h hh
  choose p deg val using each
  exact ⟨∑ i, p i, Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ => deg i),fun a => by
    simp only [Polynomial.eval_finsetSum,val]⟩

theorem along_mul {H : Finset V} {n m : ℕ} {f g : V → K} (hf : Along H n f) (hg : Along H m g) :
    Along H (n+m) (fun x => f x*g x) := by
  intro x h hh; obtain ⟨p,deg,v⟩ := hf x h hh; obtain ⟨q,dq,w⟩ := hg x h hh
  exact ⟨p*q,Polynomial.natDegree_mul_le.trans (Nat.add_le_add deg dq),fun s => by simp only [Polynomial.eval_mul,v,w]⟩

omit [Module K V] in
theorem commute (f : V → K) (u v x : V) : diff (diff f u) v x = diff (diff f v) u x := by
  simp only [diff,add_right_comm x v u]; ring

theorem aff_diff {B : Submodule K V} {f : V → K} (aff : AffineOn B f) (w : V) : AffineOn B (diff f w) := by
  intro x
  obtain ⟨a,ha⟩ := aff (x+w)
  obtain ⟨b,hb⟩ := aff x
  refine ⟨a-b,fun v => ?_⟩
  rw [commute]; change diff f (v:V) (x+w)-diff f (v:V) x = _
  rw [ha,hb]; rfl

theorem expand {I : Type} [Fintype I] {B : Submodule K V} (e : Module.Basis I K B)
    {f : V → K} (aff : AffineOn B f) (x : V) (v : B) :
    diff f (v:V) x = ∑ i, e.repr v i * diff f (e i:V) x := by
  obtain ⟨l,hl⟩ := aff x
  simp only [hl]
  have eq := congrArg l (e.sum_repr v)
  simpa only [map_sum,map_smul,smul_eq_mul] using eq.symm

/--
---
conclusion: Lax641446.BankShifts.single
---
The linear form of a bank-affine field at a fixed base acts on a shift by
its basis expansion. Each term is a coordinate of degree at most n times
a fixed difference of degree at most d.
-/
theorem single {I : Type} [Fintype I] (H : Finset V) (B : Submodule K V) (e : Module.Basis I K B)
    (f : V → K) (v : V → B) (d n : ℕ) (lines : Along H d f) (aff : AffineOn B f)
    (coords : ∀ i, Along H n (fun x => e.repr (v x) i)) : Along H (n+d) (variableDiff f v) := by
  have eq : variableDiff f v = fun x => ∑ i, e.repr (v x) i * diff f (e i:V) x :=
    funext fun x => expand e aff x (v x)
  rw [eq]; exact along_sum (fun i => along_mul (coords i) (along_diff lines (e i:V)))

/--
---
conclusion: Lax641446.BankShifts.double
---
A fixed first difference preserves affinity in the other bank. Expand the
two linear forms and commute fixed differences. Each term has one coordinate
from each variable shift and one fixed mixed difference of the field.
-/
theorem double {I J : Type} [Fintype I] [Fintype J] (H : Finset V) (B C : Submodule K V)
    (e : Module.Basis I K B) (g : Module.Basis J K C) (f : V → K) (v : V → B) (w : V → C)
    (d n m : ℕ) (lines : Along H d f) (affB : AffineOn B f) (affC : AffineOn C f)
    (cv : ∀ i, Along H n (fun x => e.repr (v x) i)) (cw : ∀ j, Along H m (fun x => g.repr (w x) j)) :
    Along H (n+(m+d)) (mixed f v w) := by
  have eq : mixed f v w = fun x => ∑ i, e.repr (v x) i * ∑ j, g.repr (w x) j *
      diff (diff f (e i:V)) (g j:V) x := by
    funext x
    rw [mixed,expand e (aff_diff affB (w x:V)) x (v x)]
    apply Finset.sum_congr rfl; intro i _
    rw [commute f (w x:V) (e i:V),expand g (aff_diff affC (e i:V)) x (w x)]
  rw [eq]
  exact along_sum (fun i => along_mul (cv i) (along_sum (fun j => along_mul (cw j)
    (along_diff (along_diff lines (e i:V)) (g j:V)))))

end
end Lax641446Proofs.BankShifts
