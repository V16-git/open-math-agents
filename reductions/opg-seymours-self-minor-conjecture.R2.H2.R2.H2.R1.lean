import OMAReductions.R_opg_seymours_self_minor_conjecture_R2_H2_R2

-- Reduction opg-seymours-self-minor-conjecture.R2.H2.R2.H2.R1 of step opg-seymours-self-minor-conjecture.R2.H2.R2.H2
-- Credit: @V16-git

/-!
# Moving a mark in a countable graph

It suffices to find a self-minor model moving a single mark in either
direction, with finitely many vertices protected. Its properness is
not assumed. If no model is proper all such moves are automorphisms,
and a diagonal argument produces a non-surjective embedding.

The extraction treats a countable clique minor directly. Otherwise,
a free ultrafilter on a sequence of distinct vertices either splits
over one finite cut, or chooses a component after every finite cut.
In the second case we protect all the vertices that cannot be separated
from this choice. There are only finitely many, since infinitely many
would give disjoint connected branches of a countable clique. Outside
the new boundary the marks escape every bounded distance, and no
remaining vertex dominates the chosen end.
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R1

open SimpleGraph Filter OMA.S_opg_seymours_self_minor_conjecture

/-- Distinct components after a finite deletion. The direction of
the move is free, and even an automorphism can serve as the model. -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
    G.Connected → (∃ r : ℕ ↪ V, ∀ n, G.Adj (r n) (r (n+1))) →
    (∀ (F : Finset V) (k : ℕ),
      {C : (G.induce ((F : Set V)ᶜ)).ConnectedComponent |
        Nonempty (Fin (k+1) ≃ C.supp)}.Finite) →
    (¬ ∃ (k : ℕ) (p : ℕ × Fin (k+1) ↪ V) (F : Finset V),
      (∀ n a, G.Adj (p (n,a)) (p (n+1,a))) ∧
      (∀ i j a d, G.Adj (p (i,a)) (p (j,d)) → j ≤ i+1) ∧
      (∀ i a y, y ∉ Set.range p → G.Adj (p (i+1,a)) y → y ∈ F)) →
    (¬ ∃ C : ℕ → Set V, (∀ i, (G.induce (C i)).Connected) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      ∀ i j, i ≠ j → ∃ a ∈ C i, ∃ b ∈ C j, G.Adj a b) →
    ∀ (S : Finset V) (x : ℕ ↪ V), (∀ i, x i ∉ S) →
      (∀ i j, ∀ s ∈ S, G.Adj (x i) s ↔ G.Adj (x j) s) →
      (∀ i j, i < j → ∀ w : G.Walk (x i) (x j), ∃ z ∈ w.support, z ∈ S) →
      ∃ i j : ℕ, i ≠ j ∧ ∃ B, IsSelfMinorModel G B ∧
        (∀ v ∈ S, v ∈ B v) ∧ x j ∈ B (x i)

/-- A sequence escaping to one end. Outside the protected set the
marks are increasingly far apart, and every remaining vertex can be
separated from a tail by a finite set avoiding that vertex. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
    G.Connected → (∃ r : ℕ ↪ V, ∀ n, G.Adj (r n) (r (n+1))) →
    (∀ (F : Finset V) (k : ℕ),
      {C : (G.induce ((F : Set V)ᶜ)).ConnectedComponent |
        Nonempty (Fin (k+1) ≃ C.supp)}.Finite) →
    (¬ ∃ (k : ℕ) (p : ℕ × Fin (k+1) ↪ V) (F : Finset V),
      (∀ n a, G.Adj (p (n,a)) (p (n+1,a))) ∧
      (∀ i j a d, G.Adj (p (i,a)) (p (j,d)) → j ≤ i+1) ∧
      (∀ i a y, y ∉ Set.range p → G.Adj (p (i+1,a)) y → y ∈ F)) →
    (¬ ∃ C : ℕ → Set V, (∀ i, (G.induce (C i)).Connected) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      ∀ i j, i ≠ j → ∃ a ∈ C i, ∃ b ∈ C j, G.Adj a b) →
    ∀ (S : Finset V) (x : ℕ ↪ V), (∀ i, x i ∉ S) →
      (∀ i j, ∀ s ∈ S, G.Adj (x i) s ↔ G.Adj (x j) s) →
      (∀ i j, i < j → ∀ w : G.Walk (x i) (x j),
        (∀ z ∈ w.support, z ∉ S) → j < w.length) →
      (∀ i j, ∃ w : G.Walk (x i) (x j), ∀ z ∈ w.support, z ∉ S) →
      (∀ T : Finset V, ∃ n : ℕ, ∀ i j, n ≤ i → n ≤ j →
        ∃ w : G.Walk (x i) (x j), ∀ z ∈ w.support, z ∉ T) →
      (∀ v ∉ S, ∃ T : Finset V, v ∉ T ∧ ∃ n : ℕ, ∀ i ≥ n,
        ∀ w : G.Walk v (x i), ∃ z ∈ w.support, z ∈ T) →
      ∃ i j : ℕ, i ≠ j ∧ ∃ B, IsSelfMinorModel G B ∧
        (∀ v ∈ S, v ∈ B v) ∧ x j ∈ B (x i)

/-- Some point of any infinite set is the image of infinitely many points
under automorphisms fixing all the prescribed vertices. -/
theorem many_preimages {V : Type} (G : SimpleGraph V)
    (hmove : ∀ (F : Finset V) (x : ℕ ↪ V), (∀ i, x i ∉ F) →
      ∃ i j : ℕ, i < j ∧ ∃ σ : G ≃g G, (∀ v ∈ F, σ v = v) ∧ σ (x i) = x j)
    (F : Finset V) (S : Set V) (hs : S.Infinite) :
    ∃ v ∈ S, {u | ∃ σ : G ≃g G, (∀ z ∈ F, σ z = z) ∧ σ u = v}.Infinite := by
  let R : V → V → Prop := fun u v => ∃ σ : G ≃g G, (∀ z ∈ F, σ z = z) ∧ σ u = v
  have : IsTrans V R := ⟨by
    rintro u v w ⟨σ, hσ, hu⟩ ⟨τ, hτ, hv⟩
    exact ⟨σ.trans τ, fun z hz => (congrArg τ (hσ z hz)).trans (hτ z hz),
      (congrArg τ hu).trans hv⟩⟩
  let y := (hs.sdiff F.finite_toSet).natEmbedding _
  let x : ℕ ↪ V := y.trans (Function.Embedding.subtype _)
  have hx (i : ℕ) : x i ∈ S ∧ x i ∉ F := (y i).property
  obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq R x
  · refine ⟨x (g 0), (hx _).1, Set.infinite_of_injective_forall_mem
      (x.injective.comp (g.injective.comp Nat.succ_injective)) ?_⟩
    intro n
    obtain ⟨σ, hσ, he⟩ := hg 0 (n+1) (Nat.succ_pos n)
    refine ⟨σ.symm, ?_, ?_⟩
    · exact fun z hz => (congrArg σ.symm (hσ z hz).symm).trans (σ.symm_apply_apply z)
    · exact (congrArg σ.symm he.symm).trans (σ.symm_apply_apply _)
  · obtain ⟨i, j, hij, hm⟩ := hmove F (g.toEmbedding.trans x) (fun n => (hx (g n)).2)
    exact (hg i j hij hm).elim

/-- Fix an increasing sequence of finite sets exhausting the vertices. At
each stage, extend the current restriction of an automorphism so that the
chosen point still has infinitely many possible preimages. The restrictions
then converge pointwise to a proper embedding. -/
theorem embedding_of_moves {V : Type} [Countable V] [Infinite V] (G : SimpleGraph V)
    (hmove : ∀ (F : Finset V) (x : ℕ ↪ V), (∀ i, x i ∉ F) →
      ∃ i j : ℕ, i < j ∧ ∃ σ : G ≃g G, (∀ v ∈ F, σ v = v) ∧ σ (x i) = x j) :
    ∃ f : G ↪g G, ¬ Function.Surjective f := by
  classical
  obtain ⟨c, _, hc⟩ := many_preimages G hmove ∅ Set.univ Set.infinite_univ
  obtain ⟨e, he⟩ := exists_surjective_nat V
  choose idx hidx using he
  let F (n : ℕ) := (Finset.range n).image e
  have mem (v : V) (n : ℕ) (hn : idx v < n) : v ∈ F n :=
    Finset.mem_image.mpr ⟨idx v, Finset.mem_range.mpr hn, hidx v⟩
  let holes (n : ℕ) (a : G ≃g G) : Set V :=
    {u | ∃ b : G ≃g G, (∀ z ∈ F n, b z = a z) ∧ b u = c}
  let State (n : ℕ) := {a : G ≃g G // (holes n a).Infinite}
  have start : (holes 0 (SimpleGraph.Iso.refl : G ≃g G)).Infinite := by
    refine hc.mono ?_
    rintro u ⟨σ, _, hu⟩
    exact ⟨σ, fun z hz => by simp [F] at hz, hu⟩
  have step (n : ℕ) (a : State n) :
      ∃ b : State (n+1), ∀ z ∈ F n, b.val z = a.val z := by
    obtain ⟨v, ⟨b, hb, hv⟩, hmany⟩ :=
      many_preimages G hmove (F (n+1)) (holes n a.val) a.property
    refine ⟨⟨b, hmany.mono ?_⟩, hb⟩
    rintro u ⟨σ, hσ, hu⟩
    exact ⟨σ.trans b, fun z hz => congrArg b (hσ z hz), (congrArg b hu).trans hv⟩
  choose advance agree using step
  let a : ∀ n, State n := Nat.rec (motive := State) ⟨_, start⟩ advance
  let f (v : V) := (a (idx v + 1)).val v
  have stable (v : V) (n : ℕ) (hn : idx v + 1 ≤ n) : (a n).val v = f v := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n h ih => exact (agree n (a n) v (mem v n h)).trans ih
  have pair (u v : V) : ∃ b : G ≃g G, b u = f u ∧ b v = f v := by
    refine ⟨(a (max (idx u + 1) (idx v + 1))).val, stable u _ (le_max_left _ _),
      stable v _ (le_max_right _ _)⟩
  have inj : Function.Injective f := by
    intro u v huv
    obtain ⟨b, hu, hv⟩ := pair u v
    exact b.injective (hu.trans (huv.trans hv.symm))
  have adj : ∀ {u v}, G.Adj (f u) (f v) ↔ G.Adj u v := by
    intro u v
    obtain ⟨b, hu, hv⟩ := pair u v
    rw [← hu, ← hv]
    exact b.map_adj_iff
  refine ⟨⟨⟨f, inj⟩, adj⟩, ?_⟩
  intro hsurj
  obtain ⟨v, hv⟩ := hsurj c
  let n := idx v + 1
  have hm : v ∈ F n := mem v n (Nat.lt_succ_self _)
  obtain ⟨u, ⟨b, hb, hu⟩, hout⟩ :=
    (a n).property.exists_notMem_finite (F n).finite_toSet
  have eq : b v = c := (hb v hm).trans hv
  exact hout ((b.injective (eq.trans hu.symm)) ▸ hm)

/-- Every improper model is given by singleton branches of an automorphism. -/
theorem iso_of_improper {V : Type} {G : SimpleGraph V} {B : V → Set V}
    (m : IsSelfMinorModel G B) (h : ¬ IsProperModel G B) :
    ∃ σ : G ≃g G, ∀ v w, w ∈ B v → σ v = w := by
  have one (v : V) {u w : V} (hu : u ∈ B v) (hw : w ∈ B v) : u = w := by
    by_contra ne
    exact h (.inr (.inl ⟨v, u, hu, w, hw, ne⟩))
  have nonempty (v : V) : ∃ x, x ∈ B v := Set.nonempty_coe_sort.mp (m.1 v).nonempty
  choose f hf using nonempty
  have inj : Function.Injective f := by
    intro u v huv
    by_contra ne
    exact Set.disjoint_left.mp (m.2.1 ne) (hf u) (huv.symm ▸ hf v)
  have surj : Function.Surjective f := by
    intro x
    by_contra hx
    exact h (.inl ⟨x, fun v hv => hx ⟨v, one v (hf v) hv⟩⟩)
  have adj : ∀ {u v}, G.Adj (f u) (f v) ↔ G.Adj u v := by
    intro u v
    constructor
    · intro huv
      by_contra hn
      exact h (.inr (.inr ⟨u, v, f u, f v, fun eq => huv.ne (congrArg f eq),
        hn, hf u, hf v, huv⟩))
    · intro huv
      obtain ⟨x, hx, y, hy, hxy⟩ := m.2.2 u v huv
      rwa [one u hx (hf u), one v hy (hf v)] at hxy
  exact ⟨⟨Equiv.ofBijective f ⟨inj, surj⟩, adj⟩, fun v _ hw => one v (hf v) hw⟩

variable {V : Type}

/-- Extract indices meeting one condition and satisfying arbitrarily
large pairwise separation requirements, even for the most recent pair. -/
theorem sparse_indices (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ atTop)
    (U : ℕ → Prop) (ok : ∀ᶠ n in (p : Filter ℕ), U n)
    (A : ℕ → ℕ → ℕ → Prop) (large : ∀ i r, ∀ᶠ n in (p : Filter ℕ), A i n r) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ i, U (g i)) ∧
      ∀ i j, i < j → A (g i) (g j) j := by
  have step (r k : ℕ) : ∃ n > k, U n ∧ ∀ i ≤ k, A i n r := by
    have many : ∀ᶠ n in (p : Filter ℕ), ∀ i ∈ Finset.range (k+1), A i n r :=
      (eventually_all_finset _).mpr (fun i _ => large i r)
    obtain ⟨n,gt,un,as⟩ := ((eventually_gt_atTop k).filter_mono hp |>.and (ok.and many)).exists
    exact ⟨n,gt,un,fun i hi => as i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩
  choose f hf using step
  obtain ⟨a,ha⟩ := ok.exists
  let g : ℕ → ℕ := Nat.rec a (fun i k => f (i+1) k)
  have mono : StrictMono g := strictMono_nat_of_lt_succ fun i => (hf (i+1) (g i)).1
  refine ⟨g,mono,?_,?_⟩
  · rintro (_ | i)
    · exact ha
    · exact (hf (i+1) (g i)).2.1
  · intro i j lt
    cases j with
    | zero => exact (Nat.not_lt_zero _ lt).elim
    | succ j => exact (hf (j+1) (g j)).2.2 (g i) (mono.monotone (Nat.le_of_lt_succ lt))

/-- The vertices that stay connected to the sequence modulo the
ultrafilter after every finite deletion not involving them are
pairwise inseparable. Outside this set there is a fixed finite cut. -/
theorem kernel_cut (G : SimpleGraph V) (p : Ultrafilter ℕ) (x : ℕ ↪ V) :
    ∃ D : Set V,
      (∀ u ∈ D, ∀ v ∈ D, ∀ F : Finset V, u ∉ F → v ∉ F →
        ∃ w : G.Walk u v, ∀ z ∈ w.support, z ∉ F) ∧
      ∀ v ∉ D, ∃ F : Finset V, v ∉ F ∧ ∀ᶠ n in (p : Filter ℕ),
        ∀ w : G.Walk v (x n), ∃ z ∈ w.support, z ∈ F := by
  classical
  let reaches (v : V) (F : Finset V) (n : ℕ) :=
    ∃ w : G.Walk v (x n), ∀ z ∈ w.support, z ∉ F
  let D : Set V := {v | ∀ F : Finset V, v ∉ F → ∀ᶠ n in (p : Filter ℕ), reaches v F n}
  refine ⟨D,?_,?_⟩
  · intro u hu v hv F fu fv
    obtain ⟨n,⟨a,ha⟩,b,hb⟩ := ((hu F fu).and (hv F fv)).exists
    refine ⟨a.append b.reverse,?_⟩
    intro z hz
    rcases (a.mem_support_append_iff b.reverse).mp hz with h | h
    · exact ha z h
    · rw [Walk.support_reverse,List.mem_reverse] at h
      exact hb z h
  · intro v hv
    by_contra no
    apply hv
    intro F fv
    rcases p.em (reaches v F) with yes | bad
    · exact yes
    apply False.elim
    refine no ⟨F,fv,bad.mono ?_⟩
    intro n hn w
    by_contra out
    exact hn ⟨w,fun z hz hf => out ⟨z,hz,hf⟩⟩

/-- Avoid a finite set and give every selected term the same adjacency
pattern on that set. -/
theorem thin_profile (G : SimpleGraph V) (p : Ultrafilter ℕ)
    (hp : (p : Filter ℕ) ≤ atTop) (x : ℕ ↪ V) (S : Finset V) :
    ∀ᶠ n in (p : Filter ℕ), x n ∉ S ∧
      ∀ s ∈ S, G.Adj (x n) s ↔ ∀ᶠ i in (p : Filter ℕ), G.Adj (x i) s := by
  classical
  have clean (s : V) : ∀ᶠ n in (p : Filter ℕ), x n ≠ s := by
    by_cases h : ∃ i, x i = s
    · obtain ⟨i,rfl⟩ := h
      exact ((eventually_gt_atTop i).filter_mono hp).mono (fun _ gt => x.injective.ne gt.ne')
    · exact Eventually.of_forall (fun n eq => h ⟨n,eq⟩)
  have clear : ∀ᶠ n in (p : Filter ℕ), ∀ s ∈ S, x n ≠ s :=
    (eventually_all_finset S).mpr (fun s _ => clean s)
  apply (clear.mono (fun n h hn => h (x n) hn rfl)).and
  apply (eventually_all_finset S).mpr
  intro s _
  rcases p.em (fun i => G.Adj (x i) s) with yes | no
  · exact yes.mono fun _ h => ⟨fun _ => yes, fun _ => h⟩
  · exact no.mono fun _ h => ⟨fun a => (h a).elim,
      fun b => ((Ultrafilter.eventually_not.mp no) b).elim⟩

/-- If each vertex outside D has a finite separator from the moving
endpoint, every walk avoiding D eventually exceeds any fixed length.
At each induction step the suffix starting on the separator is shorter. -/
theorem long_walks {V : Type} (G : SimpleGraph V) (p : Ultrafilter ℕ)
    (x : ℕ ↪ V) (D : Set V)
    (outside : ∀ v ∉ D, ∃ F : Finset V, v ∉ F ∧
      ∀ᶠ n in (p : Filter ℕ), ∀ w : G.Walk v (x n), ∃ z ∈ w.support, z ∈ F) :
    ∀ r : ℕ, ∀ v, ∀ᶠ n in (p : Filter ℕ), ∀ w : G.Walk v (x n),
      (∀ z ∈ w.support, z ∉ D) → r < w.length := by
  classical
  suffices bound : ∀ s : ℕ, ∀ v, ∀ᶠ n in (p : Filter ℕ), ∀ w : G.Walk v (x n),
      (∀ z ∈ w.support, z ∉ D) → s ≤ w.length by
    exact fun r v => bound (r+1) v
  intro s
  induction s with
  | zero =>
    exact fun _ => Eventually.of_forall fun _ _ _ => Nat.zero_le _
  | succ s ih =>
    intro v
    by_cases hv : v ∈ D
    · exact Eventually.of_forall fun _ w away => (away v w.start_mem_support hv).elim
    obtain ⟨F,hvF,meet⟩ := outside v hv
    have all : ∀ᶠ n in (p : Filter ℕ), ∀ z ∈ F, ∀ q : G.Walk z (x n),
        (∀ y ∈ q.support, y ∉ D) → s ≤ q.length :=
      (eventually_all_finset F).mpr fun z _ => ih z
    apply (meet.and all).mono
    rintro n ⟨hit,lower⟩ w away
    obtain ⟨z,hz,hF⟩ := hit w
    have ne : z ≠ v := fun e => hvF (e ▸ hF)
    have shorter := Walk.length_dropUntil_lt_length hz ne
    have enough := lower z hF (w.dropUntil z hz)
      (fun y hy => away y (w.support_dropUntil_subset_support hz hy))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt enough shorter)

/-- An infinite set whose surviving vertices stay mutually reachable
after every finite deletion yields a countable clique minor. -/
theorem clique_of_inseparable {V : Type} (G : SimpleGraph V) (D : Set V)
    (inf : D.Infinite)
    (conn : ∀ x ∈ D, ∀ y ∈ D, ∀ F : Finset V, x ∉ F → y ∉ F →
      ∃ w : G.Walk x y, ∀ z ∈ w.support, z ∉ F) :
    ∃ C : ℕ → Set V, (∀ i, (G.induce (C i)).Connected) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      ∀ i j, i ≠ j → ∃ a ∈ C i, ∃ b ∈ C j, G.Adj a b := by
  classical
  -- Cut the walk immediately before its first visit to the old branches.
  have stop (U : Set V) {x y : V} (w : G.Walk x y) (hx : x ∉ U) (hy : y ∈ U)
      (only : ∀ z ∈ w.support, z ∈ U → z = y) :
      ∃ a, G.Adj a y ∧ ∃ p : G.Walk x a, ∀ z ∈ p.support, z ∉ U := by
    induction w with
    | nil => exact (hx hy).elim
    | @cons u v b e w ih =>
      by_cases hv : v ∈ U
      · have eq := only v (List.mem_cons_of_mem _ w.start_mem_support) hv
        refine ⟨u,eq ▸ e,.nil,?_⟩
        intro z hz
        exact (List.mem_singleton.mp hz).symm ▸ hx
      · obtain ⟨a,ha,p,hp⟩ :=
          ih hv hy (fun z hz => only z (List.mem_cons_of_mem _ hz))
        refine ⟨a,ha,.cons e p,?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hx
        · exact hp z hz
  let good (A : Set V) := A.Finite ∧ (G.induce A).Connected ∧ ∃ x ∈ D, x ∈ A
  let linked (A B : Set V) := Disjoint A B ∧ ∃ x ∈ A, ∃ y ∈ B, G.Adj x y
  let State (n : ℕ) := {s : ℕ → Set V // ∀ i < n, good (s i)}
  have advance (n : ℕ) (s : State n) :
      ∃ t : State (n+1), (∀ i < n, t.val i = s.val i) ∧
        ∀ i < n, linked (t.val n) (s.val i) := by
    let U := ⋃ i : Fin n, s.val i.val
    have fin : U.Finite := Set.finite_iUnion fun i => (s.property i.val i.isLt).1
    obtain ⟨x,hx,free⟩ := inf.exists_notMem_finite fin
    have subset (i : Fin n) : s.val i.val ⊆ U :=
      fun _ hz => Set.mem_iUnion.mpr ⟨i,hz⟩
    -- Avoid every old vertex except one representative of the target branch.
    have reach (i : Fin n) : ∃ (a : V) (p : G.Walk x a),
        (∀ z ∈ p.support, z ∉ U) ∧ ∃ y ∈ s.val i.val, G.Adj a y := by
      obtain ⟨y,hy,mem⟩ := (s.property i.val i.isLt).2.2
      let F := fin.toFinset.erase y
      have out : x ∉ F := fun h => free (fin.mem_toFinset.mp (Finset.mem_erase.mp h).2)
      obtain ⟨w,hw⟩ := conn x hx y hy F out (Finset.notMem_erase _ _)
      have only (z) (hz : z ∈ w.support) (zu : z ∈ U) : z = y := by
        by_contra ne
        exact hw z hz (Finset.mem_erase.mpr ⟨ne,fin.mem_toFinset.mpr zu⟩)
      obtain ⟨a,e,p,hp⟩ := stop U w free (subset i mem) only
      exact ⟨a,p,hp,y,mem,e⟩
    choose a p off edge using reach
    let A := insert x (⋃ i : Fin n, {z | z ∈ (p i).support})
    have root : x ∈ A := Set.mem_insert _ _
    have mem (i : Fin n) {z} (hz : z ∈ (p i).support) : z ∈ A :=
      Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i,hz⟩)
    have avoid (z) (hz : z ∈ A) : z ∉ U := by
      rcases hz with rfl | hz
      · exact free
      · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
        exact off i z hi
    have valid : good A := by
      refine ⟨(Set.finite_iUnion fun i => (p i).support.finite_toSet).insert x, ?_, x,hx,root⟩
      rw [connected_iff_exists_forall_reachable]
      refine ⟨⟨x,root⟩, ?_⟩
      rintro ⟨z,hz⟩
      rcases hz with rfl | hz
      · exact Reachable.rfl
      · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
        exact ⟨((p i).takeUntil z hi).induce A
          (fun _ h => mem i ((p i).support_takeUntil_subset_support hi h))⟩
    let t (i : ℕ) := if i = n then A else s.val i
    have new : t n = A := if_pos rfl
    have keep (i : ℕ) (h : i < n) : t i = s.val i := if_neg (Nat.ne_of_lt h)
    have ok (i : ℕ) (h : i < n+1) : good (t i) := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | lt
      · rw [new]
        exact valid
      · rw [keep i lt]
        exact s.property i lt
    refine ⟨⟨t,ok⟩,keep,?_⟩
    intro i hi
    change linked (t n) (s.val i)
    rw [new]
    let j : Fin n := ⟨i,hi⟩
    exact ⟨Set.disjoint_left.mpr fun z hz ht => avoid z hz (subset j ht),
      a j,mem j (p j).end_mem_support,edge j⟩
  choose next keep join using advance
  let s : ∀ n, State n :=
    Nat.rec (motive := State) ⟨fun _ => ∅,fun _ h => (Nat.not_lt_zero _ h).elim⟩ next
  let C (i : ℕ) := (s (i+1)).val i
  have stable (i n : ℕ) (h : i+1 ≤ n) : (s n).val i = C i := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (keep n (s n) i hn).trans ih
  have later {i j : ℕ} (lt : i < j) : linked (C j) (C i) := by
    rw [← stable i j lt]
    exact join j (s j) i lt
  have pair {i j : ℕ} (ne : i ≠ j) : linked (C i) (C j) := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · obtain ⟨d,x,hx,y,hy,e⟩ := later lt
      exact ⟨d.symm,y,hy,x,hx,e.symm⟩
    · exact later gt
  exact ⟨C,fun i => ((s (i+1)).property i (Nat.lt_succ_self i)).2.1,
    fun _ _ ne => (pair ne).1,fun _ _ e => (pair e).2⟩

/-- Use the nonzero indices of the countable clique model and omit
a whole connected branch. -/
theorem clique_case {V : Type} [Countable V] (G : SimpleGraph V)
    (h : ∃ C : ℕ → Set V, (∀ i, (G.induce (C i)).Connected) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      ∀ i j, i ≠ j → ∃ a ∈ C i, ∃ b ∈ C j, G.Adj a b) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  obtain ⟨C,conn,disj,edges⟩ := h
  obtain ⟨f⟩ := nonempty_embedding_nat V
  let g (v : V) := Nat.succ (f v)
  have inj : Function.Injective g := Nat.succ_injective.comp f.injective
  obtain ⟨z,hz⟩ := Set.nonempty_coe_sort.mp (conn 0).nonempty
  exact ⟨fun v => C (g v), ⟨fun v => conn (g v),fun _ _ ne => disj (inj.ne ne),
    fun u v e => edges _ _ (inj.ne e.ne)⟩,
    .inl ⟨z,fun v hv => Set.disjoint_left.mp (disj (Nat.succ_ne_zero (f v))) hv hz⟩⟩

/-- In the absence of a large component for one cut, select points
lying in different components of its complement, with a common profile. -/
theorem separated {V : Type} (G : SimpleGraph V) (x : ℕ ↪ V) (p : Ultrafilter ℕ)
    (hp : (p : Filter ℕ) ≤ atTop) (S : Finset V)
    (small : ¬ ∃ v : V, ∀ᶠ i in (p : Filter ℕ),
      ∃ w : G.Walk v (x i), ∀ z ∈ w.support, z ∉ S) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ i, x (g i) ∉ S) ∧
      (∀ i j, ∀ s ∈ S, G.Adj (x (g i)) s ↔ G.Adj (x (g j)) s) ∧
      ∀ i j, i < j → ∀ w : G.Walk (x (g i)) (x (g j)), ∃ z ∈ w.support, z ∈ S := by
  let A (i n _r : ℕ) := ∀ w : G.Walk (x i) (x n), ∃ z ∈ w.support, z ∈ S
  have large (i r) : ∀ᶠ n in (p : Filter ℕ), A i n r := by
    rcases p.em (fun n => ∃ w : G.Walk (x i) (x n), ∀ z ∈ w.support, z ∉ S) with yes | bad
    · exact (small ⟨x i,yes⟩).elim
    apply bad.mono
    intro n hn w
    by_contra avoid
    exact hn ⟨w,fun z hz hs => avoid ⟨z,hz,hs⟩⟩
  obtain ⟨g,mono,ok,sep⟩ := sparse_indices p hp _ (thin_profile G p hp x S) A large
  exact ⟨g,mono,fun i => (ok i).1,fun i j s hs =>
    ((ok i).2 s hs).trans ((ok j).2 s hs).symm,sep⟩

/-- Diagonalize the large components over all finite cuts. Keeping
one component for S from the beginning lets the whole sequence lie
in that component. The finite separators from kernel_cut ensure that
no vertex outside S dominates this end. -/
theorem one_end {V : Type} [Countable V] (G : SimpleGraph V)
    (free : (¬ ∃ C : ℕ → Set V, (∀ i, (G.induce (C i)).Connected) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      ∀ i j, i ≠ j → ∃ a ∈ C i, ∃ b ∈ C j, G.Adj a b))
    (x : ℕ ↪ V) (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ atTop)
    (heavy : ∀ T : Finset V, ∃ v : V, ∀ᶠ i in (p : Filter ℕ),
      ∃ w : G.Walk v (x i), ∀ z ∈ w.support, z ∉ T) (F : Finset V) :
    ∃ S : Finset V, F ⊆ S ∧ ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ i, x (g i) ∉ S) ∧
      (∀ i j, ∀ s ∈ S, G.Adj (x (g i)) s ↔ G.Adj (x (g j)) s) ∧
      (∀ i j, i < j → ∀ w : G.Walk (x (g i)) (x (g j)),
        (∀ z ∈ w.support, z ∉ S) → j < w.length) ∧
      (∀ i j, ∃ w : G.Walk (x (g i)) (x (g j)), ∀ z ∈ w.support, z ∉ S) ∧
      (∀ T : Finset V, ∃ n : ℕ, ∀ i j, n ≤ i → n ≤ j →
        ∃ w : G.Walk (x (g i)) (x (g j)), ∀ z ∈ w.support, z ∉ T) ∧
      ∀ v ∉ S, ∃ T : Finset V, v ∉ T ∧ ∃ n : ℕ, ∀ i ≥ n,
        ∀ w : G.Walk v (x (g i)), ∃ z ∈ w.support, z ∈ T := by
  classical
  obtain ⟨D,conn,out⟩ := kernel_cut G p x
  have fin : D.Finite := by
    by_contra inf
    exact free (clique_of_inseparable G D inf conn)
  let S := F ∪ fin.toFinset
  have inc (z : V) (hz : z ∈ D) : z ∈ S :=
    Finset.mem_union.mpr (.inr (fin.mem_toFinset.mpr hz))
  choose c hc using heavy
  let P (T : Finset V) (i : ℕ) := ∃ w : G.Walk (c T) (x i), ∀ z ∈ w.support, z ∉ T
  have join (T : Finset V) (i j : ℕ) (hi : P T i) (hj : P T j) :
      ∃ w : G.Walk (x i) (x j), ∀ z ∈ w.support, z ∉ T := by
    obtain ⟨a,ha⟩ := hi
    obtain ⟨b,hb⟩ := hj
    refine ⟨a.reverse.append b,?_⟩
    intro z hz
    rcases (a.reverse.mem_support_append_iff b).mp hz with h | h
    · rw [Walk.support_reverse,List.mem_reverse] at h
      exact ha z h
    · exact hb z h
  obtain ⟨e,he⟩ := exists_surjective_nat (Finset V)
  let A (i n r : ℕ) :=
    (∀ w : G.Walk (x i) (x n), (∀ z ∈ w.support, z ∉ D) → r < w.length) ∧
      ∀ k ∈ Finset.range r, P (e k) n
  have large (i r) : ∀ᶠ n in (p : Filter ℕ), A i n r := by
    apply (long_walks G p x D out r (x i)).and
    exact (eventually_all_finset _).mpr fun k _ => hc (e k)
  obtain ⟨g,mono,ok,far⟩ := sparse_indices p hp _
    ((thin_profile G p hp x S).and (hc S)) A large
  have tail (T : Finset V) : ∃ n : ℕ, ∀ i ≥ n, P T (g i) := by
    obtain ⟨k,rfl⟩ := he T
    refine ⟨k+1,fun i hi => ?_⟩
    exact (far 0 i (Nat.lt_of_lt_of_le (Nat.succ_pos k) hi)).2
      k (Finset.mem_range.mpr hi)
  refine ⟨S,Finset.subset_union_left,g,mono,fun i => (ok i).1.1,?_,?_,?_,?_,?_⟩
  · exact fun i j s hs => ((ok i).1.2 s hs).trans ((ok j).1.2 s hs).symm
  · exact fun i j lt w away => (far i j lt).1 w fun z hz hd => away z hz (inc z hd)
  · exact fun i j => join S _ _ (ok i).2 (ok j).2
  · intro T
    obtain ⟨n,hn⟩ := tail T
    exact ⟨n,fun i j hi hj => join T _ _ (hn i hi) (hn j hj)⟩
  · intro v hv
    obtain ⟨T,vt,hit⟩ := out v (fun h => hv (inc v h))
    obtain ⟨n,hn⟩ := tail T
    obtain ⟨j,hj,bad⟩ := ((hc T).and hit).exists
    refine ⟨T,vt,n,?_⟩
    intro i hi w
    obtain ⟨b,avoid⟩ := join T _ j (hn i hi) hj
    obtain ⟨z,hz,mem⟩ := bad (w.append b)
    rcases (w.mem_support_append_iff b).mp hz with h | h
    · exact ⟨z,h,mem⟩
    · exact (avoid z h mem).elim

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2.H2 := by
  classical
  intro pieces endcase V _ _ G connected ray comps strip
  by_cases free : (¬ ∃ C : ℕ → Set V, (∀ i, (G.induce (C i)).Connected) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      ∀ i j, i ≠ j → ∃ a ∈ C i, ∃ b ∈ C j, G.Adj a b)
  · by_contra no
    have moves : ∀ (F : Finset V) (x : ℕ ↪ V), (∀ i, x i ∉ F) →
        ∃ i j : ℕ, i < j ∧ ∃ σ : G ≃g G, (∀ v ∈ F, σ v = v) ∧ σ (x i) = x j := by
      intro F x _
      let p := Ultrafilter.of (atTop : Filter ℕ)
      have hp : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
      have motion : ∃ a b : ℕ, a ≠ b ∧ ∃ B, IsSelfMinorModel G B ∧
          (∀ v ∈ F, v ∈ B v) ∧ x b ∈ B (x a) := by
        by_cases heavy : ∀ T : Finset V, ∃ v : V, ∀ᶠ i in (p : Filter ℕ),
            ∃ w : G.Walk v (x i), ∀ z ∈ w.support, z ∉ T
        · obtain ⟨S,inc,g,mono,out,uniform,far,one,tails,avoid⟩ :=
            one_end G free x p hp heavy F
          obtain ⟨i,j,ne,B,m,pin,hit⟩ := endcase V G connected ray comps strip free S
            ⟨fun i => x (g i),x.injective.comp mono.injective⟩ out uniform far one tails avoid
          exact ⟨g i,g j,mono.injective.ne ne,B,m,fun v hv => pin v (inc hv),hit⟩
        · obtain ⟨T,small⟩ := not_forall.mp heavy
          let S := F ∪ T
          have tiny : ¬ ∃ v : V, ∀ᶠ i in (p : Filter ℕ),
              ∃ w : G.Walk v (x i), ∀ z ∈ w.support, z ∉ S := by
            rintro ⟨v,hv⟩
            refine small ⟨v,hv.mono ?_⟩
            rintro n ⟨w,hw⟩
            exact ⟨w,fun z hz ht => hw z hz (Finset.mem_union.mpr (.inr ht))⟩
          obtain ⟨g,mono,out,uniform,sep⟩ := separated G x p hp S tiny
          obtain ⟨i,j,ne,B,m,pin,hit⟩ := pieces V G connected ray comps strip free S
            ⟨fun i => x (g i),x.injective.comp mono.injective⟩ out uniform sep
          exact ⟨g i,g j,mono.injective.ne ne,B,m,
            fun v hv => pin v (Finset.mem_union.mpr (.inl hv)),hit⟩
      obtain ⟨i,j,ne,B,m,pin,hit⟩ := motion
      obtain ⟨σ,hs⟩ := iso_of_improper m (fun a => no ⟨B,m,a⟩)
      have onF (v) (hv : v ∈ F) : σ v = v := hs v v (pin v hv)
      have mov : σ (x i) = x j := hs _ _ hit
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact ⟨i,j,lt,σ,onF,mov⟩
      · refine ⟨j,i,gt,σ.symm,?_,?_⟩
        · exact fun v hv => (congrArg σ.symm (onF v hv).symm).trans (σ.symm_apply_apply v)
        · exact (congrArg σ.symm mov.symm).trans (σ.symm_apply_apply _)
    obtain ⟨f,notsurj⟩ := embedding_of_moves G moves
    apply no
    refine ⟨fun v => {f v},⟨fun _ => Connected.of_subsingleton,?_,?_⟩,.inl ?_⟩
    · exact fun _ _ ne => Set.disjoint_singleton.mpr (f.injective.ne ne)
    · exact fun a b e => ⟨f a,rfl,f b,rfl,f.map_adj_iff.mpr e⟩
    · obtain ⟨v,hv⟩ := not_forall.mp notsurj
      exact ⟨v,fun w hw => hv ⟨w,(Set.mem_singleton_iff.mp hw).symm⟩⟩
  · exact clique_case G (Classical.byContradiction free)

end OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R1
