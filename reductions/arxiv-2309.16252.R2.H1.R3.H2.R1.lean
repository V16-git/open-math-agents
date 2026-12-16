import OMAReductions.R_arxiv_2309_16252_R2_H1_R3

-- Reduction arxiv-2309.16252.R2.H1.R3.H2.R1 of step arxiv-2309.16252.R2.H1.R3.H2
-- Credit: @V16-git

/-!
# Detecting minimal simple quotients

H1 concerns a single finite simple group. Choose a subgroup that is
a Frattini cover of a minimal simple group and generates the ambient
group by boundedly many conjugates. The intended sources of such
subgroups are minimal nonsolvable subgroups in bounded rank, and
diagonal alternating groups of degree five in large rank. Compare the
conjugacy class covering theorem in Nikolov, arXiv:2309.16252, Theorem 5.

H2 asks for an image in a finite group which survives every projection to
a minimal simple group. There are no fixed maps, lifts, or surjectivity
requirements on that image.

We obtain one fixed map by taking a finite fibre product of possible
obstructions. A free product restores generation independently at each
coordinate. The proof uses arbitrary_source and simultaneous from the
imported reduction by @Ethant35.
-/

namespace OMA.R_arxiv_2309_16252_R2_H1_R3_H2_R1

open Function Subgroup Monoid.CoprodI

/-- Bounded conjugate generation from a cover of a minimal simple group. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ m : ℕ, ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
    commutator G = ⊤ →
    (∃ t : Finset G, t.card ≤ d ∧ closure (t : Set G) = ⊤) →
    ∃ (U : Subgroup G) (P : Type) (_ : Group P) (_ : Finite P) (_ : IsSimpleGroup P)
      (p : U →* P), commutator P = ⊤ ∧
        (∀ V : Subgroup P, V ≠ ⊤ → Group.IsSolvable V) ∧
        Surjective p ∧ p.ker ≤ frattini U ∧
        ∃ c : Fin m → G, (⨆ i, U.map (MulAut.conj (c i)).toMonoidHom) = ⊤

/-- A single image in E must be visible in every minimal simple quotient of E. -/
def H2 : Prop :=
  ∃ (A : Type) (_ : Group A), Group.FG A ∧ commutator A = ⊤ ∧
    ∀ (E : Type) [Group E] [Finite E], ∃ h : A →* E,
      ∀ (P : Type) [Group P] [Finite P] [IsSimpleGroup P],
        commutator P = ⊤ → (∀ V : Subgroup P, V ≠ ⊤ → Group.IsSolvable V) →
        ∀ p : E →* P, Surjective p → p.comp h ≠ 1

/-- Only finitely many maps into a fixed finite group need to be considered. -/
lemma finite_maps (A Q : Type) [Group A] [Group Q] [Group.FG A] [Finite Q] :
    Finite (A →* Q) := by
  obtain ⟨s,hs⟩ := Group.fg_def.mp (inferInstance : Group.FG A)
  apply Finite.of_injective (fun f : A →* Q => fun x : s => f x)
  intro f g eq
  apply MonoidHom.eq_of_eqOn_dense hs
  exact fun x hx => congrFun eq ⟨x,hx⟩

/-- Take the finite fibre product of any proposed obstructions.
The condition on a map to Q can be arbitrary. -/
lemma fixed_map {A Q : Type} [Group A] [Group Q] [Group.FG A] [Finite Q]
    (good : (A →* Q) → Prop)
    (test : ∀ (E : Type) [Group E] [Finite E] (r : E →* Q), Surjective r →
      ∃ h : A →* E, good (r.comp h)) :
    ∃ f : A →* Q, good f ∧ ∀ (E : Type) [Group E] [Finite E] (r : E →* Q),
      Surjective r → ∃ h : A →* E, r.comp h = f := by
  classical
  let _ := finite_maps A Q
  let I := {f : A →* Q // good f}
  by_contra no
  have fail (i : I) : ∃ (E : Type) (_ : Group E) (_ : Finite E) (r : E →* Q),
      Surjective r ∧ ∀ h : A →* E, r.comp h ≠ i.val := by
    by_contra! ok
    exact no ⟨i.val,i.property,fun E g e r hr => ok E g e r hr⟩
  choose E gE fE r onto bad using fail
  let D : Subgroup (Q × (∀ i, E i)) :=
    { carrier := {z | ∀ i, r i (z.2 i) = z.1}
      one_mem' := fun i => map_one (r i)
      mul_mem' := by
        intro x y hx hy i
        change r i (x.2 i * y.2 i) = x.1 * y.1
        rw [map_mul,hx i,hy i]
      inv_mem' := by
        intro x hx i
        change r i (x.2 i)⁻¹ = x.1⁻¹
        rw [map_inv,hx i] }
  let p : D →* Q := (MonoidHom.fst Q _).comp D.subtype
  have hp : Surjective p := by
    intro q
    choose e he using fun i => onto i q
    exact ⟨⟨(q,e),he⟩,rfl⟩
  obtain ⟨h,hh⟩ := test D p hp
  let i : I := ⟨p.comp h,hh⟩
  let ev : D →* E i :=
    { toFun := fun x => x.val.2 i
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  apply bad i (ev.comp h)
  exact MonoidHom.ext fun a => (h a).property i

/-- Lifting against finite surjections is preserved by postcomposition
with any map of finite groups. -/
lemma push_map {A Q G : Type} [Group A] [Group Q] [Group G] [Finite Q]
    (f : A →* Q)
    (hf : ∀ (E : Type) [Group E] [Finite E] (r : E →* Q),
      Surjective r → ∃ h : A →* E, r.comp h = f)
    (s : Q →* G) (E : Type) [Group E] [Finite E] (r : E →* G) (hr : Surjective r) :
    ∃ h : A →* E, r.comp h = s.comp f := by
  let D : Subgroup (Q × E) :=
    { carrier := {z | r z.2 = s z.1}
      one_mem' := (map_one r).trans (map_one s).symm
      mul_mem' := by
        intro x y hx hy
        change r (x.2 * y.2) = s (x.1 * y.1)
        rw [map_mul,map_mul,hx,hy]
      inv_mem' := by
        intro x hx
        change r x.2⁻¹ = s x.1⁻¹
        rw [map_inv,map_inv,hx] }
  let p : D →* Q := (MonoidHom.fst Q E).comp D.subtype
  have hp : Surjective p := by
    intro q
    obtain ⟨e,he⟩ := hr (s q)
    exact ⟨⟨(q,e),he⟩,rfl⟩
  obtain ⟨h,hh⟩ := hf D p hp
  refine ⟨((MonoidHom.snd Q E).comp D.subtype).comp h,?_⟩
  rw [← hh]
  exact MonoidHom.ext fun a => (h a).property

/-- A nontrivial image of a perfect group cannot be solvable. -/
lemma detect {A P : Type} [Group A] [Group P] (hA : commutator A = ⊤)
    (small : ∀ V : Subgroup P, V ≠ ⊤ → Group.IsSolvable V)
    (f : A →* P) (ne : f ≠ 1) : Surjective f := by
  apply MonoidHom.range_eq_top.mp
  by_contra proper
  have : Group.IsSolvable f.range := small f.range proper
  have : Nontrivial f.range := by
    by_contra! trivial
    apply ne
    exact MonoidHom.ext fun x => congrArg Subtype.val
      (Subsingleton.elim (f.rangeRestrict x) 1)
  have h : commutator f.range = ⊤ := by
    have eq := map_commutator_eq A f.rangeRestrict
    rw [hA,← MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr f.rangeRestrict_surjective,
      ← commutator_def] at eq
    exact eq.symm
  exact (Group.IsSolvable.commutator_lt_top_of_nontrivial f.range).ne h

/-- Detection modulo a Frattini kernel gives generation of the whole cover. -/
lemma detect_cover {A U P : Type} [Group A] [Group U] [Group P] [Finite U]
    (hA : commutator A = ⊤) (small : ∀ V : Subgroup P, V ≠ ⊤ → Group.IsSolvable V)
    (p : U →* P) (hk : p.ker ≤ frattini U) (g : A →* U)
    (ne : p.comp g ≠ 1) : Surjective g := by
  have onto := detect hA small _ ne
  have all : g.range ⊔ p.ker = ⊤ := by
    rw [← Subgroup.comap_map_eq, MonoidHom.map_range, MonoidHom.range_eq_top.mpr onto,
      Subgroup.comap_top]
  exact MonoidHom.range_eq_top.mp (frattini_nongenerating
    (top_unique (all.ge.trans (sup_le_sup_left hk g.range))))

/-- Comparable kernels of surjections onto simple groups force
isomorphic targets. -/
lemma simple_targets {G S T : Type} [Group G] [Group S] [Group T]
    [IsSimpleGroup S] [IsSimpleGroup T] (p : G →* S) (q : G →* T)
    (hp : Surjective p) (hq : Surjective q) (hle : p.ker ≤ q.ker) :
    Nonempty (S ≃* T) := by
  have hn : (q.ker.map p).Normal := Subgroup.Normal.map inferInstance p hp
  have eq : p.ker = q.ker := by
    apply le_antisymm hle
    apply (q.ker.map_eq_bot_iff).mp
    apply hn.eq_bot_or_eq_top.resolve_right
    intro top
    obtain ⟨t,ht⟩ := exists_ne (1 : T)
    obtain ⟨x,hx⟩ := hq t
    have h : p x ∈ q.ker.map p := top.symm ▸ Subgroup.mem_top _
    obtain ⟨y,hy,he⟩ := Subgroup.mem_map.mp h
    have hx' : y / x ∈ q.ker := hle (p.div_mem_ker_iff.mpr he)
    have eq' := q.div_mem_ker_iff.mp hx'
    exact ht (hx.symm.trans (eq'.symm.trans hy))
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective p hp).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq eq).trans
      (QuotientGroup.quotientKerEquivOfSurjective q hq))⟩

/-- For each conjugate one may lift the conjugator independently. -/
lemma lift_conjugates {A G : Type} [Group A] [Group G] {m : ℕ}
    (f : A →* G) (c : Fin m → G)
    (hf : ∀ (E : Type) [Group E] [Finite E] (r : E →* G), Surjective r →
      ∃ h : A →* E, r.comp h = f)
    (E : Type) [Group E] [Finite E] (r : E →* G) (hr : Surjective r) :
    ∃ h : Monoid.CoprodI (fun _ : Fin m => A) →* E,
      r.comp h = lift (M := fun _ : Fin m => A)
        (fun i => (MulAut.conj (c i)).toMonoidHom.comp f) := by
  obtain ⟨t,ht⟩ := hf E r hr
  choose y hy using fun i => hr (c i)
  refine ⟨lift (M := fun _ : Fin m => A) (fun i => (MulAut.conj (y i)).toMonoidHom.comp t),?_⟩
  apply Monoid.CoprodI.ext_hom
  intro i
  apply MonoidHom.ext
  intro a
  have e : r (t a) = f a := DFunLike.congr_fun ht a
  simp [MulAut.conj_apply,hy,e]

/-- Projecting the free product map to coordinate j gives the map
assembled from that coordinate alone. Hence its range contains
each of the chosen conjugates of the j-th subgroup. -/
lemma project_conjugates {A J : Type} [Group A] {T : J → Type} [∀ j, Group (T j)]
    {m : ℕ} (U : ∀ j, Subgroup (T j)) (c : Fin m → ∀ j, T j)
    (gen : ∀ j, (⨆ i, (U j).map (MulAut.conj (c i j)).toMonoidHom) = ⊤)
    (g : A →* ∀ j, U j) (hit : ∀ j, Surjective ((Pi.evalMonoidHom (fun j => U j) j).comp g))
    (j : J) :
    Surjective ((Pi.evalMonoidHom T j).comp
      (lift (M := fun _ : Fin m => A) (fun i => (MulAut.conj (c i)).toMonoidHom.comp
        ((MonoidHom.pi (fun l => (U l).subtype.comp (Pi.evalMonoidHom (fun k => U k) l))).comp g)))) := by
  let s : (∀ j, U j) →* ∀ j, T j :=
    MonoidHom.pi (fun l => (U l).subtype.comp (Pi.evalMonoidHom (fun k => U k) l))
  let P := Monoid.CoprodI (fun _ : Fin m => A)
  let b : P →* ∀ j, T j :=
    lift (M := fun _ : Fin m => A) (fun i => (MulAut.conj (c i)).toMonoidHom.comp (s.comp g))
  change Surjective ((Pi.evalMonoidHom T j).comp b)
  rw [← MonoidHom.range_eq_top]
  apply top_unique
  apply (gen j).ge.trans
  apply iSup_le
  intro i
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha⟩ := hit j ⟨x,hx⟩
  refine ⟨Monoid.CoprodI.of (M := fun _ : Fin m => A) (i := i) a,?_⟩
  simp only [b,MonoidHom.comp_apply]
  have h : (g a j).val = x := congrArg Subtype.val ha
  change c i j * (g a j).val * (c i j)⁻¹ = c i j * x * (c i j)⁻¹
  rw [h]

/-- For distinct simple targets, surjectivity can be checked one
coordinate at a time. -/
lemma all_targets {B J : Type} [Group B] [Finite J]
    {T : J → Type} [∀ j, Group (T j)] [∀ j, IsSimpleGroup (T j)]
    (perf : ∀ j, commutator (T j) = ⊤)
    (distinct : ∀ i j, Nonempty (T i ≃* T j) → i = j)
    (b : B →* ∀ j, T j) (hit : ∀ j, Surjective ((Pi.evalMonoidHom T j).comp b)) :
    Surjective b := by
  let q (j : J) := (Pi.evalMonoidHom T j).comp b
  have sep (i j : J) (ne : i ≠ j) : ¬ (q i).ker ≤ (q j).ker :=
    fun h => ne (distinct i j (simple_targets (q i) (q j) (hit i) (hit j) h))
  intro y
  obtain ⟨x,hx⟩ := OMA.R_arxiv_2309_16252_R2_H1_R3.simultaneous q hit perf sep y
  exact ⟨x,funext hx⟩

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R2_H1_R3.H2 := by
  classical
  intro finite_input visibility d hd
  obtain ⟨m,cover⟩ := finite_input d hd
  obtain ⟨A,gA,fgA,perfA,see⟩ := visibility
  obtain ⟨fg,perf⟩ := OMA.R_arxiv_2309_16252_R2_H1_R3.arbitrary_source perfA m
  let B := Monoid.CoprodI (fun _ : Fin m => A)
  refine ⟨B,inferInstance,fg,perf,?_⟩
  intro J _ T _ _ _ hT distinct
  choose U P gP fP sP p perfP small onto ker gen using fun j =>
    cover (T j) (hT j).1 (hT j).2
  choose c hc using gen
  let Q := ∀ j, U j
  let q (j : J) : Q →* U j := Pi.evalMonoidHom (fun k => U k) j
  let good (v : A →* Q) : Prop := ∀ j, Surjective ((q j).comp v)
  have test (E : Type) [Group E] [Finite E] (r : E →* Q) (hr : Surjective r) :
      ∃ h : A →* E, good (r.comp h) := by
    obtain ⟨h,hh⟩ := see E
    refine ⟨h,fun j => ?_⟩
    have hj : Surjective (q j) := surjective_eval (β := fun k => U k) j
    exact detect_cover perfA (small j) (p j) (ker j) _
      (hh (P j) (perfP j) (small j) ((p j).comp ((q j).comp r))
        ((onto j).comp (hj.comp hr)))
  obtain ⟨g,hg,univ⟩ := fixed_map good test
  let s : Q →* ∀ j, T j := MonoidHom.pi fun j => (U j).subtype.comp (q j)
  let x (i : Fin m) (j : J) := c j i
  let b : B →* ∀ j, T j :=
    lift (M := fun _ : Fin m => A) (fun i => (MulAut.conj (x i)).toMonoidHom.comp (s.comp g))
  have hb : Surjective b := all_targets (fun j => (hT j).1) distinct b
    (project_conjugates U x hc g hg)
  refine ⟨b,hb,?_⟩
  intro _ _ _ E _ _ r hr _ _
  exact lift_conjugates (s.comp g) x (push_map g univ s) E r hr

end OMA.R_arxiv_2309_16252_R2_H1_R3_H2_R1
