/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Statements.Section14
public import GenericTypeI.Statements.Section15
public import GenericTypeI.FastBranch.FastMeagre
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Reduction of `FastEndpointMarkingCover` to a pointwise canonical-witness statement

This file investigates how far the witness-to-marking covering assertion
`FastEndpointMarkingCover` (`paper/generic-type-i.tex`, lines 15264--15290) can be
reduced using the Wave 16 results `canonicalArc_covers` and
`TopologicalCountabilityHyp` (`w16-p1-topdown-thm-main/src/GenericTypeI/Main.lean`,
lines 3193 and 1515).  The present file's names carry a `markingCover` prefix to avoid
clashing with those definitions if both files are imported.

The manuscript says that "there are countably many markings" because the atlas, the
background metric and the countable dense set of symmetric two-tensors are fixed once
and for all, and the remaining data (cylinder type, integers, rationals, arc box,
plane class) are countable.  In the Lean `Marking` structure, however, the background
metric and the dense set are *fields of each marking*, and the signed axis carries an
arbitrary smooth `TransverseArc`.  The manuscript's countability statement therefore
cannot be read as countability of `Marking X` itself: a proof of
`FastEndpointMarkingCover` cannot enumerate all markings, and the countability has to be
recovered by restricting to a canonical family:

* fix a background metric `gRef` and a dense countable set `V` of symmetric
  two-tensors (`TopologicalCountabilityHyp`'s first component);
* on a signed axis fix the canonical transverse arc `markingCoverArc` at the pole
  (port of `w16-p1`'s `canonicalArc`/`canonicalSignedAxisData`; `markingCoverArc_covers`
  shows that this single arc realizes condition (M4) for every marked witness whose
  graph hits the pole);
* on a reflected axis record only a mod-two class
  (`Countable (ModTwoClass (OrientationDoubleCover M) 2)`, `TopologicalCountabilityHyp`'s second
  component);
* the remaining data are `CylinderType × ℕ × ℕ × ℕ × ℕ × ℚ × ℚ × ℚ × V × Option ...`.

`MarkingCode` below is exactly this countable code, `codeToMarking` builds the
corresponding `Marking`, and `exists_markingSequence_of_pointwise` proves that a
*pointwise* canonical-witness statement yields the sequence required by
`FastEndpointMarkingCover`.  Thus the enumeration of the canonical code (given the two
countability inputs) and the canonical-axis normalization are discharged here; what
remains is the geometric construction of one marked witness per fast endpoint, which is
exactly the manuscript's use of `prop:coherent-growing-charts`,
`lem:free-material-graph` and `cor:fast-center-balls`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.SpaceOfMetrics
open DifferentialGeometry.RicciFlow
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

universe u

section MarkingCover

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M]

local instance markingCoverOne : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
  IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
    (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))

local instance markingCoverMeas : MeasurableSpace M := borel M

local instance markingCoverBorel : BorelSpace M := ⟨rfl⟩

/-- The countability input isolated from `TopologicalCountabilityHyp`
(`w16-p1-topdown-thm-main/src/GenericTypeI/Main.lean:1515`): a dense countable set of
smooth symmetric two-tensors and countability of `H₂(M; F₂)`.  Both are used to
enumerate marking data; neither is available in the snapshot library. -/
def MarkingCountabilityData : Prop :=
  (∃ V : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M),
      Dense V ∧ V.Countable) ∧
    Countable (ModTwoClass (OrientationDoubleCover M) 2)

/-- Discrete/rational code for the signed-axis data in the fixed countable atlas `A` of `M`. -/
structure SignedAxisCode (A : AmbientAtlas M) where
  chartIdx : ℕ
  dir : Fin 3
  base : Fin 3 → ℚ
  arcLo : ℚ
  arcHi : ℚ
  boxLo : Fin 3 → ℚ
  boxHi : Fin 3 → ℚ
  arc_le : arcLo ≤ arcHi
  arc_in_box_dir : boxLo dir < arcLo ∧ arcHi < boxHi dir
  base_in_box : ∀ j : Fin 3, j ≠ dir → boxLo j < base j ∧ base j < boxHi j
  coordBox_subset : coordBoxSet boxLo boxHi ⊆ (A.chart chartIdx).target
  liftChoice : Option Bool

/-- Convert a discrete `SignedAxisCode` into a `SignedAxisData M` in the atlas `A`. -/
def SignedAxisCode.toSignedAxisData {A : AmbientAtlas M} (sc : SignedAxisCode A) :
    SignedAxisData M where
  chartIdx := sc.chartIdx
  chart := A.chart sc.chartIdx
  chart_mem := A.chart_mem sc.chartIdx
  dir := sc.dir
  base := sc.base
  arcLo := sc.arcLo
  arcHi := sc.arcHi
  boxLo := sc.boxLo
  boxHi := sc.boxHi
  arc_le := sc.arc_le
  arc_in_box_dir := sc.arc_in_box_dir
  base_in_box := sc.base_in_box
  coordBox_subset := sc.coordBox_subset
  liftChoice := sc.liftChoice

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The discrete signed-axis code is countable. -/
theorem countable_signedAxisCode (A : AmbientAtlas M) :
    Countable (SignedAxisCode A) := by
  let f : SignedAxisCode A →
      ℕ × Fin 3 × (Fin 3 → ℚ) × ℚ × ℚ × (Fin 3 → ℚ) × (Fin 3 → ℚ) × Option Bool :=
    fun sc => (sc.chartIdx, sc.dir, sc.base, sc.arcLo, sc.arcHi, sc.boxLo, sc.boxHi,
      sc.liftChoice)
  refine Function.Injective.countable (f := f) ?_
  intro a b hab
  cases a
  cases b
  simp only [f, Prod.mk.injEq] at hab
  simp_all

/-- The countable code of a marking, after fixing the countable atlas `A`, the background
metric, and the dense set of symmetric two-tensors.  It contains exactly the data that the
manuscript counts: cylinder type, the four integers, three rationals, the tensor, the
discrete signed-axis code in `A`, and the reflected plane class. -/
structure MarkingCode (A : AmbientAtlas M)
    (V : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)) where
  kind : CylinderType
  J : ℕ
  Cstar : ℕ
  Creg : ℕ
  n : ℕ
  cstar : ℚ
  Tminus : ℚ
  Tplus : ℚ
  tensor : ↥V
  signed : Option (SignedAxisCode A)
  refl : Option (ModTwoClass (OrientationDoubleCover M) 2)
  Cstar_pos : 0 < Cstar
  Creg_pos : 0 < Creg
  n_pos : 0 < n
  tensor_ne : tensor.1 ≠ 0
  kind_consistent : (kind.isReflected → signed = none ∧ refl.isSome) ∧
    (¬ kind.isReflected → signed.isSome)
  bounds_pos : 0 < cstar ∧ 0 < Tminus ∧ Tminus < Tplus
  cond_radius : 2 < (cstar : ℝ) * (J : ℝ) ^ 2
  cond_integral : (Cstar : ℝ) * ∫ s in Set.Ioi (J : ℝ), s ^ (-(6 : ℝ)) ≤ 1 / 2
  cond_small : (Cstar : ℝ) * (J : ℝ) ^ (-(6 : ℝ)) < 1 / 8

/-- Build the `Marking` coded by a `MarkingCode`, for any parameterized precision choice
`defaultExponentsWith ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder`
(`paper/generic-type-i.tex:15624`), with the fixed atlas `A`, background `gRef`, dense set `V`,
coded signed-axis data, and coded reflected class. -/
def codeToMarkingWith (ECyl betaCyl EUnder : ℝ) (hbeta : 0 < betaCyl)
    (kHarmonic : ℕ) (hkH : 4 ≤ kHarmonic)
    (kOrder : ℝ → ℝ → ℕ)
    (hkOrder : ∀ K_signed K_ref : ℝ, 1 < K_signed → 1 < K_ref →
      kHarmonic + 4 ≤ kOrder K_signed K_ref)
    (A : AmbientAtlas M)
    (gRef : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (V : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (hV_dense : Dense V) (hV_cnt : V.Countable) (c : MarkingCode A V) :
    Marking (M := M) (defaultExponentsWith ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder)
    where
  atlas := A
  kind := c.kind
  J := c.J
  Cstar := c.Cstar
  Cstar_pos := c.Cstar_pos
  Creg := c.Creg
  Creg_pos := c.Creg_pos
  n := c.n
  n_pos := c.n_pos
  cstar := c.cstar
  Tminus := c.Tminus
  Tplus := c.Tplus
  background := gRef
  denseSet := V
  denseSet_dense := hV_dense
  denseSet_countable := hV_cnt
  tensor := c.tensor.1
  tensor_mem := c.tensor.2
  signed := c.signed.map SignedAxisCode.toSignedAxisData
  signed_atlas s hs := by
    rw [Option.map_eq_some_iff] at hs
    obtain ⟨sc, _, rfl⟩ := hs
    rfl
  reflected := if c.kind.isReflected then Option.map (⟨·⟩) c.refl else none
  kind_consistent := by
    constructor
    · intro hk
      obtain ⟨hsig, href⟩ := c.kind_consistent.1 hk
      simp only [hsig, Option.map_none, hk, ↓reduceIte, true_and]
      rw [Option.isSome_iff_exists] at href
      obtain ⟨r, hr⟩ := href
      rw [hr]
      rfl
    · intro hk
      have hsig := c.kind_consistent.2 hk
      rw [Option.isSome_iff_exists] at hsig ⊢
      obtain ⟨sc, hsc⟩ := hsig
      exact ⟨sc.toSignedAxisData, by simp [hsc]⟩
  bounds_pos := c.bounds_pos
  cond_radius := c.cond_radius
  cond_integral := c.cond_integral
  cond_small := c.cond_small

/-- Build the `Marking` coded by a `MarkingCode`, instantiated at `defaultExponents`. -/
def codeToMarking (ECyl betaCyl EUnder : ℝ) (hbeta : 0 < betaCyl)
    (A : AmbientAtlas M)
    (gRef : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (V : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (hV_dense : Dense V) (hV_cnt : V.Countable) (c : MarkingCode A V) :
    Marking (M := M) (defaultExponents ECyl betaCyl EUnder hbeta) :=
  codeToMarkingWith ECyl betaCyl EUnder hbeta 4 le_rfl (fun _ _ => 8) (fun _ _ _ _ => le_rfl)
    A gRef V hV_dense hV_cnt c

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The code is countable: it is an injection into a product of countable types. -/
theorem countable_markingCode (A : AmbientAtlas M)
    (V : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (hV_cnt : V.Countable) (hMod : Countable (ModTwoClass (OrientationDoubleCover M) 2)) :
    Countable (MarkingCode (M := M) A V) := by
  have _ : Countable ↥V := hV_cnt.to_subtype
  have _ : Countable (ModTwoClass (OrientationDoubleCover M) 2) := hMod
  have _ : Countable (SignedAxisCode A) := countable_signedAxisCode A
  have _ : Countable CylinderType := by
    refine Function.Injective.countable (f := fun k : CylinderType =>
      match k with | .product => (0 : ℕ) | .projective => 1 | .reflected => 2) ?_
    intro a b hab
    cases a <;> cases b <;> simp_all
  let f : MarkingCode (M := M) A V →
      CylinderType × ℕ × ℕ × ℕ × ℕ × ℚ × ℚ × ℚ × ↥V × Option (SignedAxisCode A) ×
        Option (ModTwoClass (OrientationDoubleCover M) 2) :=
    fun c => (c.kind, c.J, c.Cstar, c.Creg, c.n, c.cstar, c.Tminus, c.Tplus, c.tensor,
      c.signed, c.refl)
  refine Function.Injective.countable (f := f) ?_
  intro a b hab
  cases a
  cases b
  simp only [f, Prod.mk.injEq] at hab
  simp_all

/-- There is a nonzero tensor in a dense set of symmetric two-tensors, provided the
manifold is nonempty (`w16-p1`'s `exists_nonzero_mem_dense`). -/
private lemma exists_nonzero_mem_dense
    (gRef : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (V : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)) (hV : Dense V) :
    ∃ v ∈ V, v ≠ 0 := by
  have hne0 : gRef.toSymmTensor02Field ≠
      (0 : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) := by
    intro h0
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    let e : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
    have he_ne : e ≠ 0 := by
      intro he
      have hsingle : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) :
          EuclideanSpace ℝ (Fin 3)) = 0 := he
      have h0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) :
          EuclideanSpace ℝ (Fin 3)) 0 = 1 := by simp
      rw [hsingle] at h0
      simp at h0
    have hpos : 0 < gRef.inner x e e := gRef.pos x e he_ne
    have hval := congrArg (fun A : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M =>
      A.apply x e e) h0
    have hL : gRef.toSymmTensor02Field.apply x e e = gRef.inner x e e := rfl
    have hR : (0 : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M).apply x e e = 0 := rfl
    rw [hL, hR] at hval
    linarith
  have hopen : IsOpen ({0}ᶜ : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)) :=
    isOpen_compl_singleton
  have hne_set : ({0}ᶜ : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)).Nonempty :=
    ⟨gRef.toSymmTensor02Field, hne0⟩
  obtain ⟨v, hv_ne, hv_mem⟩ := hV.inter_open_nonempty _ hopen hne_set
  exact ⟨v, hv_mem, hv_ne⟩

/-- For every integer constant and rational radius there is a marking onset `J` satisfying
the three marking inequalities (`w16-p1`'s `exists_nat_large_for_marking`). -/
private lemma exists_nat_large_for_marking
    (Cstar : ℕ) (cstar : ℚ) (hcstar : 0 < cstar) (J₀ : ℝ) :
    ∃ J : ℕ, (J₀ ≤ (J : ℝ)) ∧ (1 ≤ J) ∧
      2 < (cstar : ℝ) * (J : ℝ) ^ 2 ∧
      (Cstar : ℝ) * ∫ s in Set.Ioi (J : ℝ), s ^ (-(6 : ℝ)) ≤ 1 / 2 ∧
      (Cstar : ℝ) * (J : ℝ) ^ (-(6 : ℝ)) < 1 / 8 := by
  have h1 : Tendsto (fun J : ℕ => (cstar : ℝ) * (J : ℝ) ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop (by exact_mod_cast hcstar)
      ((tendsto_pow_atTop (by omega : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have h_inv : Tendsto (fun J : ℕ => ((J : ℝ)⁻¹ : ℝ)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h5 : Tendsto (fun J : ℕ => (Cstar : ℝ) * ((J : ℝ) ^ (-(5 : ℝ)) / 5)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun J : ℕ => (J : ℝ) ^ (-(5 : ℝ))) atTop (𝓝 0) := by
      simpa using h_inv.pow 5
    simpa only [mul_zero, zero_div] using (hpow.div_const 5).const_mul (Cstar : ℝ)
  have h6 : Tendsto (fun J : ℕ => (Cstar : ℝ) * (J : ℝ) ^ (-(6 : ℝ))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun J : ℕ => (J : ℝ) ^ (-(6 : ℝ))) atTop (𝓝 0) := by
      simpa using h_inv.pow 6
    simpa only [mul_zero] using hpow.const_mul (Cstar : ℝ)
  obtain ⟨J, hJJ0, hJ1, hrad, hint0, hsm⟩ :=
    ((eventually_ge_atTop (Nat.ceil (max J₀ 1))).and
      ((eventually_ge_atTop 1).and
        ((h1.eventually_gt_atTop 2).and
          ((h5.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
            (h6.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))))))).exists
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint_eq : ∫ s in Set.Ioi (J : ℝ), s ^ (-(6 : ℝ)) = (J : ℝ) ^ (-(5 : ℝ)) / 5 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hJpos]
    norm_num
  refine ⟨J, ?_, hJ1, hrad, ?_, hsm⟩
  · have hceil : max J₀ 1 ≤ (J : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hJJ0)
    exact (le_max_left J₀ 1).trans hceil
  · rw [hint_eq]
    exact hint0

/-- **Parameterized countable enumeration of canonical markings for any metric set `S`**
at any horizon-chosen derivative precision `defaultExponentsWith`
(`paper/generic-type-i.tex:15624, 18203--18228`), without routing through `fastEndpointMetricSet`
or `IsFastCylindricalEndpoint`. -/
theorem exists_markingSequence_of_set_pointwise_with
    (ECyl betaCyl EUnder : ℝ) (hbeta : 0 < betaCyl)
    (kHarmonic : ℕ) (hkH : 4 ≤ kHarmonic)
    (kOrder : ℝ → ℝ → ℕ)
    (hkOrder : ∀ K_signed K_ref : ℝ, 1 < K_signed → 1 < K_ref →
      kHarmonic + 4 ≤ kOrder K_signed K_ref)
    (A : AmbientAtlas M)
    (gRef : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (V : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (hV_dense : Dense V) (hV_cnt : V.Countable)
    (hMod : Countable (ModTwoClass (OrientationDoubleCover M) 2))
    (S : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (hpoint : ∀ g ∈ S,
      ∃ c : MarkingCode (M := M) A V,
        ∃ w : MarkedWitness (M := M)
          (defaultExponentsWith ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder)
          (codeToMarkingWith ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder
            A gRef V hV_dense hV_cnt c),
          w.metric = g) :
    ∃ L : ℕ → Marking (M := M)
        (defaultExponentsWith ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder),
      (∀ n, (L n).tensor ≠ 0) ∧
      S ⊆
        ⋃ n, markedMetricSet (M := M)
          (defaultExponentsWith ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder) (L n) := by
  classical
  have _ : Countable (ModTwoClass (OrientationDoubleCover M) 2) := hMod
  obtain ⟨v0, hv0_mem, hv0_ne⟩ := exists_nonzero_mem_dense gRef V hV_dense
  obtain ⟨J0, _hJ0_ge, _hJ0_1, hrad0, hint0, hsm0⟩ :=
    exists_nat_large_for_marking 1 1 one_pos 1
  let fallback : MarkingCode (M := M) A V :=
    { kind := CylinderType.reflected
      J := J0
      Cstar := 1
      Creg := 1
      n := 1
      cstar := 1
      Tminus := 1
      Tplus := 2
      tensor := ⟨v0, hv0_mem⟩
      signed := none
      refl := some 0
      Cstar_pos := one_pos
      Creg_pos := one_pos
      n_pos := one_pos
      tensor_ne := hv0_ne
      kind_consistent := ⟨fun _ => ⟨rfl, rfl⟩, fun h => by simp [CylinderType.isReflected] at h⟩
      bounds_pos := ⟨one_pos, one_pos, by norm_num⟩
      cond_radius := by simpa using hrad0
      cond_integral := by simpa using hint0
      cond_small := by simpa using hsm0 }
  have _ : Nonempty (MarkingCode (M := M) A V) := ⟨fallback⟩
  have _ : Countable (MarkingCode (M := M) A V) := countable_markingCode A V hV_cnt hMod
  obtain ⟨seq, hseq_surj⟩ := exists_surjective_nat (MarkingCode (M := M) A V)
  let L : ℕ → Marking (M := M)
      (defaultExponentsWith ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder) := fun k =>
    codeToMarkingWith ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder
      A gRef V hV_dense hV_cnt (seq k)
  refine ⟨L, ?_, ?_⟩
  · intro n
    exact (seq n).tensor_ne
  · intro g hg
    obtain ⟨c, w, hw⟩ := hpoint g hg
    obtain ⟨k, hk⟩ := hseq_surj c
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    have hLk : L k =
        codeToMarkingWith ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder
          A gRef V hV_dense hV_cnt c := by
      dsimp only [L]
      rw [hk]
    rw [hLk]
    exact ⟨w, hw⟩

/-- **Countable enumeration of canonical markings for any metric set `S`** at
`defaultExponents`. -/
theorem exists_markingSequence_of_set_pointwise
    (ECyl betaCyl EUnder : ℝ) (hbeta : 0 < betaCyl)
    (A : AmbientAtlas M)
    (gRef : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (V : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (hV_dense : Dense V) (hV_cnt : V.Countable)
    (hMod : Countable (ModTwoClass (OrientationDoubleCover M) 2))
    (S : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (hpoint : ∀ g ∈ S,
      ∃ c : MarkingCode (M := M) A V,
        ∃ w : MarkedWitness (M := M)
          (defaultExponents ECyl betaCyl EUnder hbeta)
          (codeToMarking ECyl betaCyl EUnder hbeta A gRef V hV_dense hV_cnt c),
          w.metric = g) :
    ∃ L : ℕ → Marking (M := M) (defaultExponents ECyl betaCyl EUnder hbeta),
      (∀ n, (L n).tensor ≠ 0) ∧
      S ⊆
        ⋃ n, markedMetricSet (M := M) (defaultExponents ECyl betaCyl EUnder hbeta) (L n) :=
  exists_markingSequence_of_set_pointwise_with ECyl betaCyl EUnder hbeta 4 le_rfl
    (fun _ _ => 8) (fun _ _ _ _ => le_rfl) A gRef V hV_dense hV_cnt hMod S hpoint

/-- **Countable enumeration of canonical markings.**  Fixing a countable atlas `A`, a
background metric, a dense countable set of symmetric two-tensors, and a countable set of
mod-two classes, the pointwise statement "every fast endpoint admits a marked witness for
some marking code" produces the marking sequence required by `FastEndpointMarkingCover`. -/
theorem exists_markingSequence_of_pointwise
    (ECyl betaCyl EUnder : ℝ) (hbeta : 0 < betaCyl)
    (A : AmbientAtlas M)
    (gRef : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (V : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (hV_dense : Dense V) (hV_cnt : V.Countable)
    (hMod : Countable (ModTwoClass (OrientationDoubleCover M) 2))
    (hpoint : ∀ g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M,
      IsFastCylindricalEndpoint (defaultExponents ECyl betaCyl EUnder hbeta) g →
      ∃ c : MarkingCode (M := M) A V,
        ∃ w : MarkedWitness (M := M)
          (defaultExponents ECyl betaCyl EUnder hbeta)
          (codeToMarking ECyl betaCyl EUnder hbeta A gRef V hV_dense hV_cnt c),
          w.metric = g) :
    ∃ L : ℕ → Marking (M := M) (defaultExponents ECyl betaCyl EUnder hbeta),
      (∀ n, (L n).tensor ≠ 0) ∧
      fastEndpointMetricSet (M := M) ECyl betaCyl EUnder hbeta ⊆
        ⋃ n, markedMetricSet (M := M) (defaultExponents ECyl betaCyl EUnder hbeta) (L n) :=
  exists_markingSequence_of_set_pointwise ECyl betaCyl EUnder hbeta A gRef V hV_dense hV_cnt hMod
    (fastEndpointMetricSet (M := M) ECyl betaCyl EUnder hbeta) hpoint

/-- **Reduction of `FastEndpointMarkingCover`.**  The covering assertion follows from
(a) the countability data `MarkingCountabilityData` (dense countable set of symmetric
two-tensors and countable `H₂(M; F₂)`) and (b) the pointwise canonical-witness
statement for the codes of `MarkingCode` in the fixed countable atlas `A`. -/
theorem fastEndpointMarkingCover_of_pointwise
    (hCount : ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M],
      MarkingCountabilityData (M := M))
    (hpoint : ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
      [ConnectedSpace M]
      (A : AmbientAtlas M)
      (gRef : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
      (V : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
      (hV_dense : Dense V) (hV_cnt : V.Countable)
      (_hMod : Countable (ModTwoClass (OrientationDoubleCover M) 2))
      (ECyl betaCyl EUnder : ℝ) (hbeta : 0 < betaCyl),
      ∀ g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M,
        IsFastCylindricalEndpoint (defaultExponents ECyl betaCyl EUnder hbeta) g →
        ∃ c : MarkingCode (M := M) A V,
          ∃ w : MarkedWitness (M := M)
            (defaultExponents ECyl betaCyl EUnder hbeta)
            (codeToMarking ECyl betaCyl EUnder hbeta A gRef V hV_dense hV_cnt c),
            w.metric = g) :
    FastEndpointMarkingCover.{u} := by
  intro M _ _ _ _ _ _ ECyl betaCyl EUnder hbeta
  let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨⟨V, hV_dense, hV_cnt⟩, hMod⟩ := hCount M
  obtain ⟨A⟩ := exists_ambientAtlas M
  obtain ⟨gRef⟩ := exists_smoothRiemannianMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
  exact exists_markingSequence_of_pointwise ECyl betaCyl EUnder hbeta A gRef V
    hV_dense hV_cnt hMod (hpoint M A gRef V hV_dense hV_cnt hMod ECyl betaCyl EUnder hbeta)

end MarkingCover

end GenericTypeI
