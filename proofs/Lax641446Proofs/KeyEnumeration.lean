import Lax641446.KeyEnumeration
import Lax641446Proofs.ScoreKeys

namespace Lax641446Proofs.KeyEnumeration
open Lax641446.ScoreKeys Lax641446.KeyEnumeration

private theorem count {A B : Type} (as : List A) (f : A → List B) (n : ℕ) (len : ∀ a, (f a).length=n) :
    (as.flatMap f).length=as.length*n := by
  induction as with
  | nil => simp
  | cons a as ih => simp [ih,len,Nat.succ_mul,Nat.add_comm]

private theorem vector_size {A : Type} (alphabet : List A) (n : ℕ) : (vectors alphabet n).length = alphabet.length^n := by
  induction n with
  | zero => simp [vectors]
  | succ n ih =>
    rw [vectors,count _ _ (alphabet.length^n) (fun _ => by simp [ih]),pow_succ,Nat.mul_comm]

private theorem tuples {A : Type} (alphabet : List A) (all : ∀ x, x ∈ alphabet) (n : ℕ) (f : Fin n → A) :
    f ∈ vectors alphabet n := by
  induction n with
  | zero => simp only [vectors,List.mem_singleton]; funext i; exact Fin.elim0 i
  | succ n ih =>
    exact List.mem_flatMap.mpr ⟨f 0,all _,List.mem_map.mpr ⟨Fin.tail f,ih _,Fin.cons_self_tail f⟩⟩

private theorem row_mem {k : ℕ} (v : Cube k) : v ∈ rows k := tuples [false,true] (fun q => by cases q <;> simp) k v

private theorem recover {b n : ℕ} (names : Names b n) (w : Cube b) (i : Fin b) (loc : ∃ j, names j=some i) :
    extend names (restrictBits names w) i = w i := by
  unfold extend
  cases eq : (List.finRange n).find? (fun j => names j == some i) with
  | none =>
    obtain ⟨j,hj⟩ := loc
    have h := List.find?_eq_none.mp eq j (List.mem_finRange j)
    simp [hj] at h
  | some j =>
    have yes : (names j == some i)=true := List.find?_some (p := fun q => names q == some i) eq
    have hit : names j=some i := beq_iff_eq.mp yes
    simp [restrictBits,hit]

private theorem realized {b k g t : ℕ} (names : Names b t) (w : Cube b) (d : Description b k g)
    (covered : ∀ j i, d.1 j=some i → ∃ q, names q=some i) : read d (extend names (restrictBits names w)) = evaluate d w := by
  apply congrArg d.2
  funext j
  cases eq : d.1 j with
  | none => simp [restrictBits,eq]
  | some i => simp [restrictBits,eq,recover names w i (covered j i eq)]

private theorem read_eq {b k g : ℕ} (d : Description b k g) (w : Cube b) : read d w = evaluate d w := by
  apply congrArg d.2
  funext i
  cases eq : d.1 i <;> simp [restrictBits,eq]

/--
---
conclusion: Lax641446.KeyEnumeration.comparison
---
Each real assignment supplies its answers on the combined list. On
every named query the first occurrence has precisely that answer.
Conversely each tested row gives an actual assignment to named bits,
so agreeing on these rows is equivalent to equality on the full cube.
-/
theorem comparison {b k g : ℕ} (a d : Description b k g) :
    (rows (k+k)).length = 2^(k+k) ∧ (equal a d = true ↔ evaluate a = evaluate d) := by
  refine ⟨by simpa [rows] using vector_size [false,true] (k+k),?_⟩
  rw [equal,List.all_eq_true]
  constructor
  · intro all
    funext w
    let names : Names b (k+k) := Fin.addCases a.1 d.1
    have h := beq_iff_eq.mp (all (restrictBits names w) (row_mem _))
    have l := realized names w a (fun j i eq => ⟨Fin.castAdd k j,by simpa [names,Fin.addCases_left] using eq⟩)
    have r := realized names w d (fun j i eq => ⟨Fin.natAdd k j,by unfold names; rw [Fin.addCases_right]; exact eq⟩)
    exact l.symm.trans (h.trans r)
  · intro h x _
    exact beq_iff_eq.mpr (by simp only [read_eq,h])

private theorem row_eq {k : ℕ} (x a : Cube k) : sameRow x a=true ↔ x=a := by
  simp only [sameRow,List.all_eq_true,beq_iff_eq,List.mem_finRange,true_implies,funext_iff]

private theorem table_mem {k g : ℕ} (base : Fin g) (rs : List (Cube k)) (f : Cube k → Fin g) :
    ∃ u ∈ tables base rs, ∀ x ∈ rs, u x=f x := by
  induction rs with
  | nil => exact ⟨fun _ => base,by simp [tables],by simp⟩
  | cons a rs ih =>
    obtain ⟨u,hu,same⟩ := ih
    refine ⟨_,List.mem_flatMap.mpr ⟨f a,List.mem_finRange _,List.mem_map.mpr ⟨u,hu,rfl⟩⟩,?_⟩
    intro x hx
    by_cases eq : x=a
    · subst x; simp [(row_eq a a).mpr rfl]
    · have rest := same x ((List.mem_cons.mp hx).resolve_left eq)
      simp [row_eq,eq,rest]

private theorem table_size {k g : ℕ} (base : Fin g) (rs : List (Cube k)) : (tables base rs).length=g^rs.length := by
  induction rs with
  | nil => simp [tables]
  | cons a rs ih =>
    unfold tables
    rw [count _ _ (g^rs.length) (fun _ => by simp [ih]),List.length_finRange,List.length_cons,pow_succ,Nat.mul_comm]

private theorem candidate {b k g : ℕ} (base : Fin g) (d : Description b k g) : d ∈ candidates b k base := by
  obtain ⟨u,hu,h⟩ := table_mem base (rows k) d.2
  have eta : u=d.2 := funext (fun x => h x (row_mem x))
  rw [eta] at hu
  have names := tuples (none :: (List.finRange b).map some) (fun i => by cases i <;> simp) k d.1
  exact List.mem_flatMap.mpr ⟨d.1,names,List.mem_map.mpr ⟨d.2,hu,rfl⟩⟩

private theorem kept {b k g : ℕ} (as : List (Description b k g)) :
    (keep as).length ≤ as.length ∧ ((keep as).map evaluate).Nodup ∧
    ∀ d ∈ as, ∃ r ∈ keep as, evaluate r=evaluate d := by
  induction as with
  | nil => simp [keep]
  | cons a as ih =>
    obtain ⟨len,nd,cover⟩ := ih
    by_cases hit : (keep as).any (equal a)=true
    · rw [keep,if_pos hit]
      obtain ⟨v,hv,eq⟩ := List.any_eq_true.mp hit
      refine ⟨by simp; omega,nd,?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | tail
      · exact ⟨v,hv,((Lax641446.KeyEnumeration.comparison _ _).2.mp eq).symm⟩
      · exact cover d tail
    · rw [keep,if_neg hit]
      have fresh : evaluate a ∉ (keep as).map evaluate := by
        intro mem
        obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
        exact hit (List.any_eq_true.mpr ⟨r,hr,(Lax641446.KeyEnumeration.comparison a r).2.mpr eq.symm⟩)
      refine ⟨by simp [len],by simpa using And.intro fresh nd,?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | tail
      · exact ⟨d,List.mem_cons_self ..,rfl⟩
      · obtain ⟨v,hv,eq⟩ := cover d tail
        exact ⟨v,List.mem_cons_of_mem _ hv,eq⟩

/--
---
conclusion: Lax641446.KeyEnumeration.enumeration
---
Enumerate all lists of padded names and all grid-valued truth tables.
Scan those candidates using the bounded comparison. The retained
functions are pairwise distinct and every description has a matching
representative. The first matching index is a valid index in the list.
-/
theorem enumeration (b k : ℕ) {g : ℕ} (base : Fin g) :
    (candidates b k base).length = (b+1)^k*g^(2^k) ∧
    (keys b k base).length ≤ (candidates b k base).length ∧
    ((keys b k base).map evaluate).Nodup ∧ ∀ a : Description b k g,
      ∃ h : rank base a < (keys b k base).length, evaluate ((keys b k base)[rank base a]'h) = evaluate a := by
  have n := kept (candidates b k base)
  refine ⟨?_,n.1,n.2.1,?_⟩
  · rw [candidates,count _ _ (g^(2^k))]
    · simp [vector_size]
    · intro name; simp [table_size,rows,vector_size]
  · intro a
    obtain ⟨r,hr,eq⟩ := n.2.2 a (candidate base a)
    have existsMatch : ∃ d ∈ keys b k base, equal a d = true := ⟨r,hr,(Lax641446.KeyEnumeration.comparison a r).2.mpr eq.symm⟩
    have lt := List.findIdx_lt_length_of_exists existsMatch
    exact ⟨lt,((Lax641446.KeyEnumeration.comparison _ _).2.mp (List.findIdx_getElem (w := lt))).symm⟩

/--
---
conclusion: Lax641446.KeyEnumeration.numbering
---
Reading a retained index gives a semantic key. Coverage makes this
map surjective and the absence of duplicates makes it injective. Its
inverse returns exactly the index found by executable search.
-/
theorem numbering (b k : ℕ) {g : ℕ} (base : Fin g) :
    ∃ e : Key b k g ≃ Fin (keys b k base).length, ∀ a : Description b k g,
      (e ⟨evaluate a,a,rfl⟩).val = rank base a := by
  let ds := keys b k base
  let f (i : Fin ds.length) : Key b k g := ⟨evaluate (ds.get i),ds.get i,rfl⟩
  have all := Lax641446.KeyEnumeration.enumeration b k base
  have inj : Function.Injective f := by
    intro i j h
    have eq := congrArg Subtype.val h
    have nd := all.2.2.1
    let ix (v : Fin ds.length) : Fin (ds.map evaluate).length := ⟨v.val,by simp⟩
    have obs : (ds.map evaluate).get (ix i) = (ds.map evaluate).get (ix j) := by simpa [ix,f] using eq
    have same := (List.nodup_iff_injective_get.mp nd) obs
    have val := congrArg (fun z : Fin (ds.map evaluate).length => z.val) same
    exact Fin.ext val
  have sur : Function.Surjective f := by
    rintro ⟨_,d,rfl⟩
    obtain ⟨h,eq⟩ := all.2.2.2 d
    exact ⟨⟨_,h⟩,Subtype.ext eq⟩
  let e := Equiv.ofBijective f ⟨inj,sur⟩
  refine ⟨e.symm,?_⟩
  intro a
  obtain ⟨h,eq⟩ := all.2.2.2 a
  have target : f ⟨rank base a,h⟩=⟨evaluate a,a,rfl⟩ := Subtype.ext eq
  rw [←target]
  exact congrArg Fin.val (e.symm_apply_apply ⟨rank base a,h⟩)

/--
---
conclusion: Lax641446.KeyEnumeration.grid
---
Use the checked enumeration to number the semantic rounding keys.
The constant zero and one grid descriptions already give two distinct
keys. On every local score, rounding its truth table first and running
the finite index search gives exactly the score's rounded key number.
-/
theorem grid (b k A m : ℕ) (hA : 0 < A) (hm : 0 < m) :
    let base := (0 : Fin (2*A*m+1))
    let n := (keys b k base).length
    2 ≤ n ∧ ∃ C : Coding b n, C.arity = k ∧ C.radius = A ∧ C.mesh = m ∧
      ∀ (names : Names b k) (f : Cube k → ℝ),
        (C.round (fun w => f (restrictBits names w))).val = rank base (names,fun r => gridIndex A m (f r)) := by
  let base := (0 : Fin (2*A*m+1))
  let n := (keys b k base).length
  obtain ⟨e,lookup⟩ := Lax641446.KeyEnumeration.numbering b k base
  let constKey (v : Fin (2*A*m+1)) : Key b k (2*A*m+1) := ⟨fun _ => v,(fun _ => none,fun _ => v),rfl⟩
  have large : 0 < 2*A*m := by positivity
  let one : Fin (2*A*m+1) := ⟨1,by omega⟩
  have diff : e (constKey base) ≠ e (constKey one) := by
    intro h
    have clash := congrArg (fun K : Key b k (2*A*m+1) => (K.val (fun _ => false)).val) (e.injective h)
    exact Nat.zero_ne_one clash
  have two : 2 ≤ n := by
    by_contra! small
    apply diff
    have h := (e (constKey base)).isLt
    have h' := (e (constKey one)).isLt
    apply Fin.ext
    change (e (constKey base)).val < n at h
    change (e (constKey one)).val < n at h'
    omega
  let C : Coding b n := ⟨k,A,m,hm,e⟩
  refine ⟨two,C,rfl,rfl,rfl,?_⟩
  intro names f
  let d : Description b k (2*A*m+1) := (names,fun r => gridIndex A m (f r))
  have found : roundKey base (gridIndex A m) (fun w => f (restrictBits names w)) = (⟨evaluate d,d,rfl⟩ : Key b k (2*A*m+1)) := by
    apply Subtype.ext
    funext w
    exact Lax641446.ScoreKeys.round_local base (gridIndex A m) names f w
  change (e (roundKey base (gridIndex A m) (fun w => f (restrictBits names w)))).val = rank base d
  rw [found]
  exact lookup d

end Lax641446Proofs.KeyEnumeration
