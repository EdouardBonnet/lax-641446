import Lax641446.BlockLayout
import Mathlib.Tactic

namespace Lax641446Proofs.BlockLayout
open Lax641446.BlockLayout Lax641446.ClauseOracle Lax641446.ClauseInterpolation Lax641446.TagFields Lax641446.OraclePacking
open Lax641446.RankWalk
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K] {d m : ℕ} (u : Fin m → Vec K d)

theorem diagBlock_val (std : ∀ i, ∃ j, u j=Pi.single i 1) (v : Vec K d) : (diagBlock u std v).val=diag v := by
  funext a b
  simp only [diagBlock,Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,atom,outer,
    (std _).choose_spec,Pi.single_apply,diag]
  by_cases e : a=b
  · subst b; simp [mul_ite]
  · simp [mul_ite,e]

/--
---
conclusion: Lax641446.BlockLayout.diagonal
---
Expand a diagonal block in the outer products of the standard basis
vectors, which occur as columns of the pencil.
-/
theorem diagonal (std : ∀ i, ∃ j, u j=Pi.single i 1) (v : Vec K d) : diag v ∈ span u := (diagBlock_val u std v) ▸ (diagBlock u std v).property

/--
---
conclusion: Lax641446.BlockLayout.positions
---
The block labels consist of the 3 address blocks, the 2 banks of 3 tag
blocks, and one block for each of the 92 selector labels.
-/
theorem positions : Fintype.card Groups=101 := by
  have h := Lax641446.ClauseOracle.counts.2
  simp [Groups,Fintype.card_sum,Fintype.card_prod,h]

/--
---
conclusion: Lax641446.BlockLayout.selectors
---
The selected pencil block has just one nonzero diagonal coordinate.
Reading the designated coordinate of each selector block recovers the
unit matrix at the specified master selector.
-/
theorem selectors (std : ∀ i, ∃ j, u j=Pi.single i 1) (k : Fin d) (s : Name) :
    readMaster u k (select u std k s)=selector s := by
  ext i j
  rcases i with (⟨a,i⟩|⟨b,a,i⟩)|p <;> rcases j with (⟨c,j⟩|⟨e,c,j⟩)|q <;>
    simp [readMaster,select,coord,addr,tag,selector,apply_ite]
  split <;> simp [diagBlock_val,diag]

/--
---
conclusion: Lax641446.BlockLayout.shifts
---
Subtracting or replacing a diagonal stays inside the span. Flatten each
block matrix and distinguish the same block and the same local index.
-/
theorem shifts (std : ∀ i, ∃ j, u j=Pi.single i 1) (T : AddressBlocks u) :
    flatten u (offBlocks u std T)=off (flatten u T) ∧
    flatten u (diagonalBlocks u std (fun x => x-1) T)=diagonalMinus (flatten u T) ∧
    flatten u (diagonalBlocks u std (fun x => x^2-x) T)=diagonalBool (flatten u T) := by
  refine ⟨?_,?_,?_⟩ <;> ext ⟨a,i⟩ ⟨b,j⟩ <;>
    by_cases hab : a=b <;> by_cases hij : i=j <;> simp_all [flatten,off,offBlocks,diagBlock_val,diag,diagonalBlocks,diagonalMinus,diagonalBool]

/--
---
conclusion: Lax641446.BlockLayout.bank_read
---
In a principal tag bank, both tested indices must carry the designated
bank label. All other entries vanish.
-/
theorem bank_read (k : Fin d) (r : Bool) (B : AddressBlocks u) :
    readMaster u k (put u r B) = lift (bank r (flatten u B)) := by
  ext i j
  rcases i with (⟨a,i⟩|⟨b,a,i⟩)|p <;> rcases j with (⟨c,j⟩|⟨e,c,j⟩)|q <;>
    simp [readMaster,coord,put,addr,tag,lift,bank,flatten,apply_ite]
  split <;> simp

end
end Lax641446Proofs.BlockLayout
