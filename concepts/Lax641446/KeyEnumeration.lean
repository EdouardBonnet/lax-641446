import Lax641446.ScoreKeys

/-!
---
title: Executable enumeration and comparison of semantic score keys
type: construction
---
Compare two bounded lists of bit queries by enumerating the Boolean
answers on their combined list. A first-occurrence lookup extends each
answer string consistently to the named bits. Number the distinct
semantic keys by retaining one representative of each comparison class.
-/
namespace Lax641446.KeyEnumeration
open Lax641446.ScoreKeys

/-- All fixed-length tuples over a supplied finite list. -/
def vectors {A : Type} (alphabet : List A) : (n : ℕ) → List (Fin n → A)
  | 0 => [Fin.elim0]
  | n+1 => alphabet.flatMap (fun a => (vectors alphabet n).map (Fin.cons a))

def rows (k : ℕ) := vectors [false,true] k

def extend {b n : ℕ} (names : Names b n) (r : Cube n) (i : Fin b) :=
  ((List.finRange n).find? (fun j => names j == some i)).elim false r

def read {b k g : ℕ} (d : Description b k g) (w : Cube b) :=
  d.2 (fun i => (d.1 i).elim false w)

def equal {b k g : ℕ} (a b' : Description b k g) :=
  (rows (k+k)).all fun r =>
    let w := extend (Fin.addCases a.1 b'.1) r
    read a w == read b' w

axiom comparison {b k g : ℕ} (a d : Description b k g) :
    (rows (k+k)).length = 2^(k+k) ∧ (equal a d = true ↔ evaluate a = evaluate d)

def sameRow {k : ℕ} (a d : Cube k) := (List.finRange k).all fun i => a i == d i

def tables {k g : ℕ} (base : Fin g) : List (Cube k) → List (Cube k → Fin g)
  | [] => [fun _ => base]
  | a::as => (List.finRange g).flatMap fun v =>
      (tables base as).map fun f x => if sameRow x a then v else f x

def candidates (b k : ℕ) {g : ℕ} (base : Fin g) : List (Description b k g) :=
  (vectors (none :: (List.finRange b).map some) k).flatMap fun names => (tables base (rows k)).map (fun f => (names,f))

def keep {b k g : ℕ} : List (Description b k g) → List (Description b k g)
  | [] => []
  | a::as =>
    let ks := keep as
    if ks.any (equal a) then ks else a::ks

def keys (b k : ℕ) {g : ℕ} (base : Fin g) := keep (candidates b k base)

def rank {b k g : ℕ} (base : Fin g) (a : Description b k g) := (keys b k base).findIdx (equal a)

axiom enumeration (b k : ℕ) {g : ℕ} (base : Fin g) :
    (candidates b k base).length = (b+1)^k*g^(2^k) ∧
    (keys b k base).length ≤ (candidates b k base).length ∧
    ((keys b k base).map evaluate).Nodup ∧ ∀ a : Description b k g,
      ∃ h : rank base a < (keys b k base).length, evaluate ((keys b k base)[rank base a]'h) = evaluate a

axiom numbering (b k : ℕ) {g : ℕ} (base : Fin g) :
    ∃ e : Key b k g ≃ Fin (keys b k base).length, ∀ a : Description b k g,
      (e ⟨evaluate a,a,rfl⟩).val = rank base a

axiom grid (b k A m : ℕ) (hA : 0 < A) (hm : 0 < m) :
    let base := (0 : Fin (2*A*m+1))
    let n := (keys b k base).length
    2 ≤ n ∧ ∃ C : Coding b n, C.arity = k ∧ C.radius = A ∧ C.mesh = m ∧
      ∀ (names : Names b k) (f : Cube k → ℝ),
        (C.round (fun w => f (restrictBits names w))).val = rank base (names,fun r => gridIndex A m (f r))

end Lax641446.KeyEnumeration
