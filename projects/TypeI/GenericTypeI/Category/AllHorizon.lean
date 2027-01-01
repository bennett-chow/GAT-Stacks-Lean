module

public import GenericTypeI.Statements.Section01
public import GenericTypeI.Defs.Blackbox5Preview
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Baire.BaireMeasurable
public import DifferentialGeometry.Geometry.Metric.Family.TensorNorm

/-!
# Section 3: a Baire category criterion at regular times

This file formalizes Section 3 of `paper/generic-type-i.tex` (lines 498--580) on top of the
compiled target statements in `GenericTypeI/Statements/Section01.lean`.

The two extra inputs of Section 3 are taken as explicit hypotheses:
- `ThmCriterionPart1Statement M` (Section 2: `HasBryantBlowUp ↔ HasTypeIISingularity`);
- `SmoothDependenceRegularSlab M`, the smooth-dependence property at regular times;
- `ImmortalLinearDecay M`, the linear curvature decay for immortal solutions (Black Box 5,
  Bamler's long-time curvature estimate).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

open Filter Set
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.SpaceOfMetrics

universe u

variable (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]

/-- The Section 3 smooth-dependence property at regular times
(`paper/generic-type-i.tex`, lines 498--516): for every metric `g₀` and every regular time
`0 ≤ v < T(g₀)` there is an open neighbourhood `W` of `g₀` in `Met(M)` on which `v` is a regular
time for every `g ∈ W` and on which `g ↦ K_g(u)` is continuous at `g₀` for every `0 ≤ u ≤ v`.
Here `K_g(u) = curvatureMax g u = max_M |Rm_{g(u)}|`.

The paper derives this from smooth dependence for the strictly parabolic Ricci--DeTurck equation
and its coordinate diffeomorphisms (DeTurck; Chow--Lu--Ni, Ch. 2, §6), via the implicit function
theorem. -/
def SmoothDependenceRegularSlab : Prop :=
  letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  ∀ (g₀ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (v : ℝ), 0 ≤ v →
    ENNReal.ofReal v < maximalTime g₀.toMetric →
    ∃ W : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M), IsOpen W ∧ g₀ ∈ W ∧
      (∀ g ∈ W, ENNReal.ofReal v < maximalTime g.toMetric) ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ v →
        ContinuousAt (fun g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M =>
          curvatureMax g.toMetric u) g₀

/-- Linear curvature decay along immortal solutions: for every metric with
`maximalTime g = ⊤` there is `C` with `K_g(t) ≤ C / (t + 1)` for all `t ≥ 0`
(`paper/generic-type-i.tex`, lines 536--540).  This is the consequence of Bambler's long-time
curvature estimate, Black Box 5 (`BamLongCor12Statement`), on the orientation double and over the
finitely many components. -/
def ImmortalLinearDecay : Prop :=
  letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  ∀ g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M, maximalTime g.toMetric = ⊤ →
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → curvatureMax g.toMetric t ≤ C / (t + 1)

/-- Part 1 of `thm:criterion` alone turns generic Type I singularities into meagreness of
Bryant-producing metrics: `residual` is the complement of the meagre ideal, and
`killed by hCrit1: a finite singularity fails to be Type I iff it is Type II iff it is a Bryant
blow-up (`paper/generic-type-i.tex`, lines 68--83 and 332--344). -/
theorem thmMainEquivMeagre_of_crit1 (hCrit1 : ThmCriterionPart1Statement M) :
    ThmMainEquivMeagreStatement M := by
  have hpt : ∀ g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M,
      (maximalTime g.toMetric < ⊤ → HasTypeISingularity g.toMetric) ↔
        ¬ HasBryantBlowUp g.toMetric := by
    intro g
    constructor
    · intro hI hb
      have hII : HasTypeIISingularity g.toMetric := (hCrit1 g).mp hb
      exact (hasTypeI_iff_not_hasTypeII g.toMetric hII.1).mp (hI hII.1) hII
    · intro hb hI
      by_contra hTI
      exact hb ((hCrit1 g).mpr ((hasTypeII_iff_not_hasTypeI g.toMetric hI).mpr hTI))
  have hset :
      {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M |
          (maximalTime g.toMetric < ⊤ → HasTypeISingularity g.toMetric)} =
        {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M | HasBryantBlowUp g.toMetric}ᶜ := by
    ext g
    simpa using hpt g
  unfold ThmMainEquivMeagreStatement ThmMainTypeIStatement ThmMainBryantMeagreStatement
  change {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M |
      (maximalTime g.toMetric < ⊤ → HasTypeISingularity g.toMetric)} ∈
      residual (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ↔
    {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M | HasBryantBlowUp g.toMetric}ᶜ ∈
      residual (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
  rw [hset]


section SupContinuity

/-- The spatial maximum `x ↦ sSup (range (F x))` of a jointly continuous family on a compact
index space is continuous.  This is the elementary compactness argument behind continuity in time
of `K_g(t) = max_M |Rm_{g(t)}|` on a regular time slab. -/
theorem continuous_sSup_range_of_continuous
    {X : Type*} [TopologicalSpace X] {ι : Type*} [TopologicalSpace ι]
    [CompactSpace ι] [Nonempty ι] {F : X → ι → ℝ}
    (hF : Continuous fun p : X × ι => F p.1 p.2) :
    Continuous fun x => sSup (Set.range (F x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨y₀, -, hsup, hle⟩ :=
    isCompact_univ.exists_sSup_image_eq_and_ge (s := Set.univ) Set.univ_nonempty
      (hF.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hsup' : sSup (Set.range (F x₀)) = F x₀ y₀ := by
    simpa [Function.comp_def] using hsup
  have hle' : ∀ y : ι, F x₀ y ≤ F x₀ y₀ := fun y => hle y trivial
  have hbdd : ∀ x : X, BddAbove (Set.range (F x)) := fun x => by
    simpa [Set.image_univ] using isCompact_univ.bddAbove_image (f := fun y : ι => F x y)
      (hF.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hmax : ∀ x : X, ∃ y : ι, sSup (Set.range (F x)) = F x y := by
    intro x
    obtain ⟨y, -, hy, -⟩ :=
      isCompact_univ.exists_sSup_image_eq_and_ge (s := Set.univ) Set.univ_nonempty
        (hF.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact ⟨y, by simpa [Function.comp_def] using hy⟩
  -- upper bound: the tube lemma around `{x₀} × univ`
  have hupper : ∀ᶠ x in 𝓝 x₀, sSup (Set.range (F x)) < F x₀ y₀ + ε := by
    set n : Set (X × ι) := {p | F p.1 p.2 < F x₀ y₀ + ε} with hn
    have hnopen : IsOpen n := isOpen_lt hF continuous_const
    have hsub : ({x₀} : Set X) ×ˢ (Set.univ : Set ι) ⊆ n := by
      rintro ⟨x, y⟩ ⟨rfl, -⟩
      exact lt_of_le_of_lt (hle' y) (lt_add_of_pos_right _ hε)
    have hmem : n ∈ 𝓝ˢ[Set.univ ×ˢ (Set.univ : Set ι)]
        (({x₀} : Set X) ×ˢ (Set.univ : Set ι)) := by
      simpa using (hnopen.mem_nhdsSet).mpr hsub
    obtain ⟨u, hu, hux⟩ :=
      generalized_tube_lemma_left (s' := (Set.univ : Set X)) (t := (Set.univ : Set ι))
        isCompact_singleton isCompact_univ hmem
    have hu' : u ∈ 𝓝 x₀ := by simpa using hu
    filter_upwards [hu'] with x hx
    obtain ⟨y, hy⟩ := hmax x
    rw [hy]
    exact hux (show (x, y) ∈ u ×ˢ (Set.univ : Set ι) from ⟨hx, mem_univ y⟩)
  -- lower bound: evaluate at a point attaining the maximum
  have hlower : ∀ᶠ x in 𝓝 x₀, F x₀ y₀ - ε < sSup (Set.range (F x)) := by
    have hfx : Continuous fun x : X => F x y₀ := hF.comp (continuous_id.prodMk continuous_const)
    filter_upwards [hfx.continuousAt (isOpen_Ioi.mem_nhds (sub_lt_self _ hε))] with x hx
    exact lt_of_lt_of_le hx (le_csSup (hbdd x) (Set.mem_range_self y₀))
  filter_upwards [hupper, hlower] with x hx1 hx2
  rw [Real.dist_eq, abs_lt, hsup']
  exact ⟨by linarith, by linarith⟩

end SupContinuity


section CurvatureTimeContinuity

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]

/-- Restricting the time set preserves continuity of a tensor family. -/
theorem tensor0SFamilyContinuousOnSet_mono
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    {s : ℕ} {A : ℝ → (x : N) → DifferentialGeometry.Tensor0SBundle.Tensor0SSpace s I x}
    {K K' : Set ℝ}
    (h : DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet
      (I := I) (M := N) s K A) (hsub : K' ⊆ K) :
    DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet
      (I := I) (M := N) s K' A := by
  unfold DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet at h ⊢
  let φ : {t : ℝ // t ∈ K'} × N → {t : ℝ // t ∈ K} × N :=
    fun q => (⟨q.1.1, hsub q.1.2⟩, q.2)
  have hφ : Continuous φ :=
    Continuous.prodMk ((continuous_subtype_val.comp continuous_fst).subtype_mk
      (fun q => hsub q.1.2)) continuous_snd
  exact h.comp hφ

/-- Joint continuity of the pointwise curvature norm `(t, x) ↦ |Rm_{g(t)}|(x)` on a compact
regular time slab `[a, b] ⊂ [0, T(g))`.  This is smoothness in time of the maximal Ricci flow
(`FlowTo.joint`), transported to the full Riemann tensor by `IsSolutionOn.rm04Cont`. -/
theorem continuous_curvatureNormAt_slab [Nonempty M]
    (g0 : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) {a b : ℝ}
    (ha : 0 ≤ a) (hb : ENNReal.ofReal b < maximalTime g0.toMetric) :
    Continuous (fun q : Set.Icc a b × M => curvatureNormAt g0.toMetric q.1.1 q.2) := by
  let inst1 : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  obtain ⟨T, hbT, ⟨F⟩⟩ :=
    exists_flowTo_gt_of_lt_maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      g0.toMetric hb
  have hK : Set.Icc a b ⊆ Set.Ico 0 T := fun t ht =>
    ⟨le_trans ha ht.1, lt_of_le_of_lt ht.2 hbT⟩
  have hmetric := tensor0SFamilyContinuousOnSet_mono
    F.isSolution.smoothMetric.metricTensor_cont hK
  have hrm := tensor0SFamilyContinuousOnSet_mono
    (A := fun t x => F.S.base.rm04 t x) F.isSolution.rm04Cont hK
  have hnorm := DifferentialGeometry.Tensor0SBundle.continuous_normSq0S_family
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (s := 4) (K := Set.Icc a b)
    F.S.family.metric (fun t x => F.S.base.rm04 t x) hmetric hrm
  have heq : (fun q : Set.Icc a b × M => Real.sqrt
        (DifferentialGeometry.Tensor0SBundle.normSq0S (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (F.S.family.metric q.1.1) q.2 4 (F.S.base.rm04 q.1.1 q.2))) =
      fun q : Set.Icc a b × M => curvatureNormAt g0.toMetric q.1.1 q.2 := by
    funext q
    rw [curvatureNormAt_eq_flow (g0 := g0.toMetric) F (le_trans ha q.1.2.1)
      (lt_of_le_of_lt q.1.2.2 hbT) q.2]
    rfl
  rw [← heq]
  exact hnorm.sqrt

/-- Continuity in time of `K_g(t) = max_M |Rm_{g(t)}|` on a compact regular time slab. -/
theorem continuousOn_curvatureMax_slab [Nonempty M]
    (g0 : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) {a b : ℝ}
    (ha : 0 ≤ a) (hb : ENNReal.ofReal b < maximalTime g0.toMetric) :
    ContinuousOn (fun t : ℝ => curvatureMax g0.toMetric t) (Set.Icc a b) := by
  have hcont := continuous_curvatureNormAt_slab g0 ha hb
  have hsup := continuous_sSup_range_of_continuous
    (F := fun (t : Set.Icc a b) (x : M) => curvatureNormAt g0.toMetric t.1 x) hcont
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  exact hsup

end CurvatureTimeContinuity


section LowerSemicontinuity

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]

omit [CompactSpace M] in
/-- The set `{g : Met(M) | v` is a regular time of `g`}` is open (`paper/generic-type-i.tex`,
line 501). -/
theorem isOpen_maximalTime_gt (hSmoothDep : SmoothDependenceRegularSlab M) {v : ℝ}
    (hv : 0 ≤ v) :
    IsOpen {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M |
      ENNReal.ofReal v < maximalTime g.toMetric} := by
  rw [isOpen_iff_mem_nhds]
  intro g₀ hg₀
  obtain ⟨W, hW, hgW, hWsub, -⟩ := hSmoothDep g₀ v hv hg₀
  exact Filter.mem_of_superset (hW.mem_nhds hgW) hWsub

omit [CompactSpace M] in
/-- For fixed rationals `0 ≤ u < v`, the function
`g ↦ ⨆ (_ : v < T(g)), (1+u)² K_g(u) (θ(v) - θ(u))` is lower semicontinuous: it is continuous
on the open set where `v` is a regular time and vanishes identically outside it
(`paper/generic-type-i.tex`, lines 498--516). -/
theorem lowerSemicontinuous_regularTest (hSmoothDep : SmoothDependenceRegularSlab M)
    {u v : ℚ} (hu : 0 ≤ u) (huv : u < v) :
    LowerSemicontinuous
      (fun g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M =>
        ⨆ (_ : ENNReal.ofReal (v : ℝ) < maximalTime g.toMetric),
          ENNReal.ofReal ((1 + (u : ℝ)) ^ 2 * curvatureMax g.toMetric (u : ℝ) *
            (allHorizonTheta (ENNReal.ofReal (v : ℝ)) -
              allHorizonTheta (ENNReal.ofReal (u : ℝ))))) := by
  have huvR : (u : ℝ) < (v : ℝ) := by exact_mod_cast huv
  have hvpos : (0 : ℚ) < v := lt_of_le_of_lt hu huv
  have hvR : (0 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hvpos.le
  intro g₀ a ha
  beta_reduce at ha ⊢
  have hSopen : IsOpen {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M |
      ENNReal.ofReal (v : ℝ) < maximalTime g.toMetric} :=
    isOpen_maximalTime_gt (M := M) hSmoothDep hvR
  by_cases hg₀ : ENNReal.ofReal (v : ℝ) < maximalTime g₀.toMetric
  · rw [iSup_pos hg₀] at ha
    obtain ⟨-, -, -, -, hcont⟩ := hSmoothDep g₀ (v : ℝ) hvR hg₀
    have hK : ContinuousAt (fun g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M =>
        curvatureMax g.toMetric (u : ℝ)) g₀ :=
      hcont (u : ℝ) (by exact_mod_cast hu) huvR.le
    have hreal : ContinuousAt (fun g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M =>
        (1 + (u : ℝ)) ^ 2 * curvatureMax g.toMetric (u : ℝ) *
          (allHorizonTheta (ENNReal.ofReal (v : ℝ)) -
            allHorizonTheta (ENNReal.ofReal (u : ℝ)))) g₀ :=
      (hK.const_mul _).mul_const _
    have hterm : ContinuousAt (fun g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M =>
        ENNReal.ofReal ((1 + (u : ℝ)) ^ 2 * curvatureMax g.toMetric (u : ℝ) *
          (allHorizonTheta (ENNReal.ofReal (v : ℝ)) -
            allHorizonTheta (ENNReal.ofReal (u : ℝ))))) g₀ :=
      ENNReal.continuous_ofReal.continuousAt.comp hreal
    filter_upwards [hterm (isOpen_Ioi.mem_nhds ha), hSopen.mem_nhds hg₀] with g hg hgS
    rwa [iSup_pos hgS]
  · rw [iSup_neg hg₀] at ha
    filter_upwards with g
    by_cases hg : ENNReal.ofReal (v : ℝ) < maximalTime g.toMetric
    · rw [iSup_pos hg]
      exact lt_of_lt_of_le ha (by positivity)
    · rw [iSup_neg hg]
      exact ha

/-- `allHorizonFunctional M` is the supremum of the regular-time tests, so it is lower
semicontinuous (`paper/generic-type-i.tex`, lines 524--530). -/
theorem allHorizonFunctional_lowerSemicontinuous (hSmoothDep : SmoothDependenceRegularSlab M) :
    LowerSemicontinuous (allHorizonFunctional M) := by
  unfold allHorizonFunctional
  exact lowerSemicontinuous_biSup fun u hu =>
    lowerSemicontinuous_biSup fun v huv =>
      lowerSemicontinuous_regularTest (M := M) hSmoothDep hu huv

/-- Each sublevel set `D_m = {P ≤ m}` is closed (`paper/generic-type-i.tex`, line 532). -/
theorem allHorizonSublevel_isClosed (hSmoothDep : SmoothDependenceRegularSlab M) (m : ℕ) :
    IsClosed (allHorizonSublevel M m) := by
  have h := (allHorizonFunctional_lowerSemicontinuous (M := M) hSmoothDep).isClosed_preimage
    (m : ℝ≥0∞)
  simpa [allHorizonSublevel, Set.preimage, Set.mem_Iic] using h

end LowerSemicontinuity


section BasicSets

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]

/-- The superlevel sets `{P > a}` of the all-horizon functional are open
(`paper/generic-type-i.tex`, line 530). -/
theorem isOpen_allHorizonFunctional_gt (hSmoothDep : SmoothDependenceRegularSlab M)
    (a : ℝ≥0∞) : IsOpen {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M |
      a < allHorizonFunctional M g} :=
  (allHorizonFunctional_lowerSemicontinuous hSmoothDep).isOpen_preimage a

/-- `{P = ∞}` is a `Gδ` set (`paper/generic-type-i.tex`, lines 536--540). -/
theorem isGδ_allHorizonFunctional_top (hSmoothDep : SmoothDependenceRegularSlab M) :
    IsGδ {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M | allHorizonFunctional M g = ⊤} := by
  have hset : {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M |
      allHorizonFunctional M g = ⊤} =
      ⋂ m : ℕ, {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M |
        (m : ℝ≥0∞) < allHorizonFunctional M g} := by
    ext g
    simp only [Set.mem_iInter]
    constructor
    · intro h m
      simp only [Set.mem_ofPred_eq]
      rw [h]
      exact ENNReal.natCast_lt_top m
    · intro h
      by_contra hne
      obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hne
      exact absurd (h m) (not_lt.mpr hm.le)
  rw [hset]
  exact IsGδ.iInter fun m => (isOpen_allHorizonFunctional_gt (M := M) hSmoothDep _).isGδ

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M] in
/-- The open union `⋃_m interior (D_m)` is open (`paper/generic-type-i.tex`, line 543). -/
theorem isOpen_allHorizonOpenDenseUnion :
    IsOpen (allHorizonOpenDenseUnion M) :=
  isOpen_iUnion fun _ => isOpen_interior

end BasicSets


section BamLong

open DifferentialGeometry.RicciFlow.Surgery.Topology in
/-- Black Box 5 implies linear curvature decay on an orientable closed three-manifold
(`paper/generic-type-i.tex`, lines 536--540): Bamler's pointwise bound
`|Rm_t| < C/(t+1)` passes to the spatial maximum `K_g(t) = max_M |Rm_t|`.

The general (non-orientable) case requires Bamler's estimate on the orientation double of `M`,
which is not formalized here; this is the orientable case of the stated consequence. -/
private theorem immortalLinearDecay_of_bamLongCor12_aux
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ N] [CompactSpace N] [T2Space N]
    [Nonempty N] [SigmaCompactSpace N]
    [BoundarylessManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 N]
    (hBam : BamLongCor12Statement)
    (hOri : Nonempty
      (DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection N)) :
    ImmortalLinearDecay N := by
  intro g hT
  obtain ⟨C, hC⟩ := hBam N g.toMetric hOri hT
  refine ⟨C, fun t ht => ?_⟩
  obtain ⟨x, hx, -⟩ := curvatureMax_attained (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := N)
    g.toMetric t
  rw [hx]
  exact (hC t ht x).le

/-- Black Box 5 implies linear curvature decay on an orientable closed three-manifold
(`paper/generic-type-i.tex`, lines 536--540): Bamler's pointwise bound
`|Rm_t| < C/(t+1)` passes to the spatial maximum `K_g(t) = max_M |Rm_t|`.

The general (non-orientable) case requires Bamler's estimate on the orientation double of `M`,
which is not formalized here; this is the orientable case of the stated consequence. -/
theorem immortalLinearDecay_of_bamLongCor12
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ N] [CompactSpace N] [T2Space N]
    [Nonempty N] [SigmaCompactSpace N]
    [BoundarylessManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N]
    (hBam : BamLongCor12Statement)
    (hOri : Nonempty
      (DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection N)) :
    ImmortalLinearDecay N := by
  have hOne : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 N :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := N) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  exact @immortalLinearDecay_of_bamLongCor12_aux N _ _ _ _ _ _ _ _ hOne hBam hOri

end BamLong



section MeagreComplement

variable {X : Type*} [TopologicalSpace X] [BaireSpace X]

/-- In a Baire space, if the complement of a countable union of closed sets is meagre, then the
union of their interiors is dense. -/
theorem dense_iUnion_interior_of_isMeagre_compl {D : ℕ → Set X}
    (hD : ∀ m, IsClosed (D m)) (h : IsMeagre ((⋃ m, D m)ᶜ)) :
    Dense (⋃ m, interior (D m)) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  by_contra hdis
  have hBaire : BaireSpace U := @IsOpen.baireSpace X _ _ U hU
  have hval : IsOpenMap (Subtype.val : U → X) := hU.isOpenEmbedding_subtypeVal.isOpenMap
  have hB : IsMeagre ((Subtype.val : U → X) ⁻¹' ((⋃ m, D m)ᶜ)) :=
    h.preimage_of_isOpenMap continuous_subtype_val hval
  have hDnd : ∀ m, IsNowhereDense ((Subtype.val : U → X) ⁻¹' (D m)) := by
    intro m
    rw [(hD m).preimage continuous_subtype_val |>.isNowhereDense_iff]
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have himage : (Subtype.val : U → X) '' interior ((Subtype.val : U → X) ⁻¹' (D m)) ⊆ D m := by
      rintro y ⟨z, hz, rfl⟩
      exact interior_subset (s := (Subtype.val : U → X) ⁻¹' (D m)) hz
    have hopen : IsOpen ((Subtype.val : U → X) '' interior ((Subtype.val : U → X) ⁻¹' (D m))) :=
      hval _ isOpen_interior
    have hsub : (Subtype.val : U → X) '' interior ((Subtype.val : U → X) ⁻¹' (D m)) ⊆
        interior (D m) :=
      interior_maximal himage hopen
    have hxint : x.1 ∈ interior (D m) := hsub ⟨x, hx, rfl⟩
    exact hdis ⟨x.1, x.2, Set.mem_iUnion.mpr ⟨m, hxint⟩⟩
  have hDmeagre : IsMeagre (⋃ m, (Subtype.val : U → X) ⁻¹' (D m)) :=
    isMeagre_iUnion fun m => (hDnd m).isMeagre
  have htotal : IsMeagre (Set.univ : Set U) := by
    refine (hB.union hDmeagre).mono ?_
    intro x hx
    by_cases hxB : x.1 ∈ (⋃ m, D m)ᶜ
    · exact Or.inl hxB
    · exact Or.inr (by simpa using not_not.mp hxB)
  exact (@not_isMeagre_of_isOpen U _ hBaire Set.univ isOpen_univ
    (Set.nonempty_iff_univ_nonempty.mp hUne.to_subtype)) htotal

/-- For the complement of a countable union of closed sets in a Baire space, meagreness is
equivalent to denseness of the union of the interiors. -/
theorem isMeagre_compl_iUnion_iff_dense {D : ℕ → Set X}
    (hD : ∀ m, IsClosed (D m)) :
    IsMeagre ((⋃ m, D m)ᶜ) ↔ Dense (⋃ m, interior (D m)) := by
  constructor
  · exact dense_iUnion_interior_of_isMeagre_compl hD
  · intro hd
    have hC : IsNowhereDense ((⋃ m, interior (D m))ᶜ) := by
      have hpair : IsClosed ((⋃ m, interior (D m))ᶜ) ∧
          IsNowhereDense ((⋃ m, interior (D m))ᶜ) := by
        refine (isClosed_isNowhereDense_iff_compl
          (s := (⋃ m, interior (D m))ᶜ)).mpr ⟨?_, ?_⟩
        · simpa using isOpen_iUnion fun _ => isOpen_interior
        · simpa using hd
      exact hpair.2
    refine hC.isMeagre.mono ?_
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_iUnion] at hx ⊢
    exact fun ⟨m, hm⟩ => hx ⟨m, interior_subset hm⟩

/-- For the complement of a countable union of closed sets in a Baire space, meagreness is
equivalent to nowhere denseness. -/
theorem isMeagre_compl_iUnion_iff_nowhereDense {D : ℕ → Set X}
    (hD : ∀ m, IsClosed (D m)) :
    IsMeagre ((⋃ m, D m)ᶜ) ↔ IsNowhereDense ((⋃ m, D m)ᶜ) := by
  rw [isMeagre_compl_iUnion_iff_dense hD]
  constructor
  · intro hd
    have hC : IsNowhereDense ((⋃ m, interior (D m))ᶜ) := by
      have hpair : IsClosed ((⋃ m, interior (D m))ᶜ) ∧
          IsNowhereDense ((⋃ m, interior (D m))ᶜ) := by
        refine (isClosed_isNowhereDense_iff_compl
          (s := (⋃ m, interior (D m))ᶜ)).mpr ⟨?_, ?_⟩
        · simpa using isOpen_iUnion fun _ => isOpen_interior
        · simpa using hd
      exact hpair.2
    exact hC.mono (by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_iUnion] at hx ⊢
      exact fun ⟨m, hm⟩ => hx ⟨m, interior_subset hm⟩)
  · intro hnd
    exact dense_iUnion_interior_of_isMeagre_compl hD hnd.isMeagre

end MeagreComplement




section TerminalBlowup

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]

/-- In dimension three, the curvature maximum is unbounded on every left-neighbourhood of a
finite maximal time.  This strengthens `curvatureMax_unbounded_of_maximalTime_lt_top` using the
extension theorem: a uniform bound on a terminal slab would extend the flow past its maximal
time. -/
theorem curvatureMax_unbounded_on_terminal_slab [Nonempty M]
    (g0 : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (hfin : maximalTime g0.toMetric < ⊤) :
    ∀ ε : ℝ, 0 < ε → ∀ A : ℝ, ∃ t : ℝ,
      (maximalTime g0.toMetric).toReal - ε ≤ t ∧
        t < (maximalTime g0.toMetric).toReal ∧ A < curvatureMax g0.toMetric t := by
  intro ε hε A
  by_contra h
  push Not at h
  let T := maximalTime g0.toMetric
  have hTpos : 0 < T := maximalTime_pos (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) g0.toMetric
  have hTne : T ≠ ⊤ := ne_of_lt hfin
  have hτpos : 0 < T.toReal := ENNReal.toReal_pos hTpos.ne' hTne
  obtain ⟨P, hmax⟩ := exists_flowTo_at_maximalTime_of_lt_top g0.toMetric hfin
  have hmaxTime : maximalTime g0.toMetric = ENNReal.ofReal T.toReal :=
    maximalTime_eq_ofReal_of_maximalFlow (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) P hmax
  have hbound_exists : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t < T.toReal →
      curvatureMax g0.toMetric t ≤ C := by
    by_cases hετ : ε < T.toReal
    · set b : ℝ := T.toReal - ε / 2 with hbdef
      have hbpos : 0 ≤ b := by dsimp [b]; linarith
      have hbτ : b < T.toReal := by dsimp [b]; linarith
      have hcont : ContinuousOn (fun s : ℝ => curvatureMax g0.toMetric s) (Set.Icc 0 b) :=
        continuousOn_curvatureMax_slab (M := M) g0 (le_refl (0 : ℝ)) (by
          rw [show maximalTime g0.toMetric = ENNReal.ofReal T.toReal from hmaxTime]
          exact (ENNReal.ofReal_lt_ofReal_iff hτpos).mpr hbτ)
      obtain ⟨C1, hC1⟩ := isCompact_Icc.bddAbove_image hcont
      refine ⟨max (max C1 A) 0, le_max_right _ _, ?_⟩
      intro t ht0 htτ
      by_cases ht : t ≤ b
      · have hleC1 : curvatureMax g0.toMetric t ≤ C1 := hC1 ⟨t, ⟨ht0, ht⟩, rfl⟩
        exact le_trans hleC1 (le_trans (le_max_left C1 A) (le_max_left (max C1 A) 0))
      · have hterm : T.toReal - ε ≤ t := by dsimp [b] at ht; linarith
        exact le_trans (h t hterm htτ)
          (le_trans (le_max_right C1 A) (le_max_left (max C1 A) 0))
    · refine ⟨max A 0, le_max_right _ _, ?_⟩
      intro t ht0 htτ
      have hterm : T.toReal - ε ≤ t := by linarith
      exact le_trans (h t hterm htτ) (le_max_left A 0)
  obtain ⟨C, hCnonneg, hKbound⟩ := hbound_exists
  have hRm : Rm04NormSqBoundedAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := M) P.S P.S.base.rm04 := by
    refine ⟨C ^ 2, ?_⟩
    intro t x ht0 htT
    have hK : curvatureMax g0.toMetric t ≤ C := hKbound t ht0 htT
    have hKnonneg : 0 ≤ curvatureMax g0.toMetric t := curvatureMax_nonneg g0.toMetric t
    have hpoint : curvatureNormAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (M := M) g0.toMetric t x ≤ curvatureMax g0.toMetric t :=
      curvatureNormAt_le_curvatureMax (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (M := M) g0.toMetric t x
    have hpoint_nonneg : 0 ≤ curvatureNormAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (M := M) g0.toMetric t x := curvatureNormAt_nonneg (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (M := M) g0.toMetric t x
    have hsq : curvatureNormSq (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) P.S
        P.S.base.rm04 t x = (curvatureNormAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (M := M) g0.toMetric t x) ^ 2 := by
      unfold curvatureNormSq
      rw [curvatureNormAt_eq_flow (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
        g0.toMetric P ht0 htT x]
      rw [Real.sq_sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S_nonneg
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (P.S.family.metric t) x 4
        ((DifferentialGeometry.Geometry.Curvature.metricRm04 (P.S.family.metric t)) x))]
      simp only [SolutionOn.family, SolutionFamily.rm04]
    rw [hsq]
    nlinarith
  have hext : extendsPastTerminalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := M) P.time_pos P.S :=
    extends_of_rmBounded (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
      P.isSolution (rm04Realizes_metric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (M := M) P.S) hRm
  obtain ⟨δ, hδ, ⟨Q⟩⟩ := flow_to_extend (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (M := M) P hext
  have hle : ENNReal.ofReal (T.toReal + δ) ≤ maximalTime g0.toMetric := by
    have hmem : T.toReal + δ ∈ maximalTimeEnds (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (M := M) g0.toMetric := ⟨Q⟩
    exact le_sSup (Set.mem_image_of_mem ENNReal.ofReal hmem)
  have hle' : T.toReal + δ ≤ T.toReal :=
    (ENNReal.ofReal_le_ofReal_iff hτpos.le).mp (by
      have hle2 := hle
      rw [hmaxTime] at hle2
      exact hle2)
  linarith

end TerminalBlowup







section ThetaAndRealSup

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]

theorem allHorizonTheta_nonneg (t : ℝ≥0∞) : 0 ≤ allHorizonTheta t := by
  unfold allHorizonTheta
  split_ifs with h
  · norm_num
  · positivity

theorem allHorizonTheta_of_ne_top {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    allHorizonTheta t = t.toReal / (1 + t.toReal) := by
  unfold allHorizonTheta
  exact ite_eq_right ht

theorem allHorizonTheta_mono : Monotone allHorizonTheta := by
  intro s t hst
  rcases eq_or_ne t ⊤ with rfl | ht
  · rw [allHorizonTheta_top]
    have hs1 : allHorizonTheta s ≤ 1 := by
      rcases eq_or_ne s ⊤ with rfl | hs
      · simp
      · rw [allHorizonTheta_of_ne_top hs, div_le_one (by positivity)]
        linarith [ENNReal.toReal_nonneg (a := s)]
    exact hs1
  · have hs : s ≠ ⊤ := ne_top_of_le_ne_top ht hst
    rw [allHorizonTheta_of_ne_top hs, allHorizonTheta_of_ne_top ht]
    have h1 : s.toReal ≤ t.toReal := ENNReal.toReal_mono ht hst
    have e1 : s.toReal / (1 + s.toReal) = 1 - 1 / (1 + s.toReal) := by
      field_simp
      ring
    have e2 : t.toReal / (1 + t.toReal) = 1 - 1 / (1 + t.toReal) := by
      field_simp
      ring
    rw [e1, e2]
    have h2 : (0 : ℝ) < 1 + s.toReal := by linarith [ENNReal.toReal_nonneg (a := s)]
    have h3 : 1 + s.toReal ≤ 1 + t.toReal := by linarith
    have h4 := one_div_le_one_div_of_le h2 h3
    linarith

theorem allHorizonTheta_lt_one {t : ℝ≥0∞} (ht : t ≠ ⊤) : allHorizonTheta t < 1 := by
  rw [allHorizonTheta_of_ne_top ht, div_lt_one (by positivity)]
  linarith [ENNReal.toReal_nonneg (a := t)]

theorem allHorizonTheta_strictMono : StrictMono allHorizonTheta := by
  intro s t hst
  rcases eq_or_ne t ⊤ with rfl | ht
  · have hs : s ≠ ⊤ := ne_of_lt hst
    rw [allHorizonTheta_top, allHorizonTheta_of_ne_top hs]
    have hlt := allHorizonTheta_lt_one hs
    rwa [allHorizonTheta_of_ne_top hs] at hlt
  · have hs : s ≠ ⊤ := ne_top_of_le_ne_top ht hst.le
    rw [allHorizonTheta_of_ne_top hs, allHorizonTheta_of_ne_top ht]
    have h1 : s.toReal < t.toReal := (ENNReal.toReal_lt_toReal hs ht).mpr hst
    have h2 : (0 : ℝ) < 1 + s.toReal := by linarith [ENNReal.toReal_nonneg (a := s)]
    have h3 : 1 + s.toReal < 1 + t.toReal := by linarith
    calc
      s.toReal / (1 + s.toReal) = 1 - 1 / (1 + s.toReal) := by
        field_simp
        ring
      _ < 1 - 1 / (1 + t.toReal) := by
        have h4 := one_div_lt_one_div_of_lt h2 h3
        linarith
      _ = t.toReal / (1 + t.toReal) := by
        field_simp
        ring

theorem allHorizonTheta_sub_of_ne_top {T : ℝ≥0∞} (hT : T ≠ ⊤) {u : ℝ}
    (hu : 0 ≤ u) :
    allHorizonTheta T - allHorizonTheta (ENNReal.ofReal u) =
      (T.toReal - u) / ((1 + T.toReal) * (1 + u)) := by
  rw [allHorizonTheta_of_ne_top hT, allHorizonTheta_ofReal hu]
  have h1 : (1 + T.toReal) ≠ 0 := by positivity
  have h2 : (1 + u) ≠ 0 := by positivity
  field_simp
  ring

theorem allHorizonTheta_eq_one_iff {t : ℝ≥0∞} : allHorizonTheta t = 1 ↔ t = ⊤ := by
  constructor
  · intro h
    by_contra ht
    rw [allHorizonTheta_of_ne_top ht] at h
    have hpos : (0 : ℝ) < 1 + t.toReal := by positivity
    rw [div_eq_iff hpos.ne'] at h
    linarith [ENNReal.toReal_nonneg (a := t)]
  · rintro rfl
    exact allHorizonTheta_top

theorem continuousAt_allHorizonTheta_of_ne_top {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    ContinuousAt allHorizonTheta t := by
  have hcont : ContinuousAt (fun s : ℝ≥0∞ => s.toReal) t := ENNReal.continuousAt_toReal ht
  have h1 : ContinuousAt (fun s : ℝ≥0∞ => s.toReal / (1 + s.toReal)) t :=
    hcont.div (continuousAt_const.add hcont) (by positivity)
  refine h1.congr ?_
  filter_upwards [(isOpen_Iio (a := (⊤ : ℝ≥0∞))).mem_nhds (lt_top_iff_ne_top.mpr ht)] with s hs
  exact (allHorizonTheta_of_ne_top (ne_of_lt hs)).symm

theorem tendsto_allHorizonTheta_ofReal_nhds {a : ℝ} :
    Tendsto (fun x : ℝ => allHorizonTheta (ENNReal.ofReal x)) (𝓝 a)
      (𝓝 (allHorizonTheta (ENNReal.ofReal a))) :=
  (continuousAt_allHorizonTheta_of_ne_top (ENNReal.ofReal_ne_top)).comp
    ENNReal.continuous_ofReal.continuousAt

theorem tendsto_allHorizonTheta_ofReal_atTop :
    Tendsto (fun x : ℝ => allHorizonTheta (ENNReal.ofReal x)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => (1 + x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
  have h2 : Tendsto (fun x : ℝ => 1 - (1 + x)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h1
  have h2' : Tendsto (fun x : ℝ => 1 - (1 + x)⁻¹) atTop (𝓝 1) := by
    simpa using h2
  refine h2'.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
  have hx0 : (1 + x) ≠ 0 := by positivity
  rw [allHorizonTheta_ofReal hx, div_eq_mul_inv]
  have key : (1 + x)⁻¹ * ((1 + x) - 1) = 1 - (1 + x)⁻¹ := by
    rw [mul_sub, mul_one, inv_mul_cancel₀ hx0]
  rw [← key]
  ring


/-- A sequence of rationals `v n > u` tending to `T` from below, along which `θ (ofReal ·)`
converges to `θ T`. -/
theorem exists_rat_seq_theta (u : ℚ) (hu : 0 ≤ u) {T : ℝ≥0∞}
    (huT : ENNReal.ofReal (u : ℝ) < T) :
    ∃ v : ℕ → ℚ, (∀ n, u < v n) ∧ (∀ n, ENNReal.ofReal (v n : ℝ) < T) ∧
      Tendsto (fun n => allHorizonTheta (ENNReal.ofReal (v n : ℝ))) atTop
        (𝓝 (allHorizonTheta T)) := by
  have hu0 : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  rcases eq_or_ne T ⊤ with rfl | hT
  · refine ⟨fun n => u + (n : ℚ) + 1, ?_, ?_, ?_⟩
    · intro n
      have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
      linarith
    · intro n
      exact ENNReal.ofReal_lt_top
    · have hlim : Tendsto (fun n : ℕ => ((u : ℝ) + (n : ℝ) + 1)) atTop atTop := by
        refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have := tendsto_allHorizonTheta_ofReal_atTop.comp hlim
      simpa only [Function.comp_def, allHorizonTheta_top, Rat.cast_add, Rat.cast_natCast,
        Rat.cast_one] using this
  · have hu_t : (u : ℝ) < T.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal hu0 hT).mp huT
    choose v hv using fun n : ℕ =>
      exists_rat_btwn (show max ((u : ℝ)) (T.toReal - 1 / ((n : ℝ) + 1)) < T.toReal from
        max_lt hu_t (by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith))
    refine ⟨v, ?_, ?_, ?_⟩
    · intro n
      have h1 : (u : ℝ) < (v n : ℝ) := lt_of_le_of_lt (le_max_left _ _) (hv n).1
      exact_mod_cast h1
    · intro n
      have hv0 : (0 : ℝ) ≤ (v n : ℝ) :=
        le_of_lt (lt_of_le_of_lt hu0 (lt_of_le_of_lt (le_max_left _ _) (hv n).1))
      exact (ENNReal.ofReal_lt_iff_lt_toReal (a := (v n : ℝ)) hv0 hT).mpr (hv n).2
    · have hlim : Tendsto (fun n : ℕ => max ((u : ℝ)) (T.toReal - 1 / ((n : ℝ) + 1)))
          atTop (𝓝 T.toReal) := by
        have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have h2 : Tendsto (fun n : ℕ => T.toReal - 1 / ((n : ℝ) + 1)) atTop (𝓝 T.toReal) := by
          simpa using (tendsto_const_nhds.sub h1)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds ?_ ?_
        · intro n
          exact le_max_right _ _
        · intro n
          refine max_le hu_t.le ?_
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      have hvlim : Tendsto (fun n : ℕ => (v n : ℝ)) atTop (𝓝 T.toReal) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds ?_ ?_
        · intro n
          exact (hv n).1.le
        · intro n
          exact (hv n).2.le
      have hcomp := (tendsto_allHorizonTheta_ofReal_nhds (a := T.toReal)).comp hvlim
      simpa only [Function.comp_def, ENNReal.ofReal_toReal hT] using hcomp


/-- Each rational regular-time test with `v` replaced by `T(g)` is bounded by `P`
(`paper/generic-type-i.tex`, lines 532--536). -/
theorem ofReal_test_le_allHorizonFunctional
    (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) {u : ℚ} (hu : 0 ≤ u)
    (huT : ENNReal.ofReal (u : ℝ) < maximalTime g.toMetric) :
    ENNReal.ofReal ((1 + (u : ℝ)) ^ 2 * curvatureMax g.toMetric (u : ℝ) *
      (allHorizonTheta (maximalTime g.toMetric) -
        allHorizonTheta (ENNReal.ofReal (u : ℝ)))) ≤ allHorizonFunctional M g := by
  obtain ⟨v, huv, hvT, hvlim⟩ := exists_rat_seq_theta u hu huT
  have hA : 0 ≤ (1 + (u : ℝ)) ^ 2 * curvatureMax g.toMetric (u : ℝ) :=
    mul_nonneg (sq_nonneg _) (curvatureMax_nonneg g.toMetric (u : ℝ))
  have hstep : ∀ n, ENNReal.ofReal ((1 + (u : ℝ)) ^ 2 * curvatureMax g.toMetric (u : ℝ) *
      (allHorizonTheta (ENNReal.ofReal (v n : ℝ)) -
        allHorizonTheta (ENNReal.ofReal (u : ℝ)))) ≤ allHorizonFunctional M g := by
    intro n
    unfold allHorizonFunctional
    exact le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le (v n) (le_iSup_of_le (huv n)
      (le_iSup_of_le (hvT n) le_rfl))))
  have hlim : Tendsto (fun n => ENNReal.ofReal ((1 + (u : ℝ)) ^ 2 *
      curvatureMax g.toMetric (u : ℝ) *
      (allHorizonTheta (ENNReal.ofReal (v n : ℝ)) -
        allHorizonTheta (ENNReal.ofReal (u : ℝ))))) atTop
      (𝓝 (ENNReal.ofReal ((1 + (u : ℝ)) ^ 2 * curvatureMax g.toMetric (u : ℝ) *
        (allHorizonTheta (maximalTime g.toMetric) -
          allHorizonTheta (ENNReal.ofReal (u : ℝ)))))) := by
    have h1 : Tendsto (fun n => allHorizonTheta (ENNReal.ofReal (v n : ℝ)) -
        allHorizonTheta (ENNReal.ofReal (u : ℝ))) atTop
        (𝓝 (allHorizonTheta (maximalTime g.toMetric) -
          allHorizonTheta (ENNReal.ofReal (u : ℝ)))) :=
      hvlim.sub tendsto_const_nhds
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (h1.const_mul ((1 + (u : ℝ)) ^ 2 * curvatureMax g.toMetric (u : ℝ)))
  exact le_of_tendsto hlim (Eventually.of_forall hstep)


/-- Rationals approaching a real `u > 0` from below, staying nonnegative. -/
theorem exists_rat_seq_below {u : ℝ} (hu : 0 < u) :
    ∃ w : ℕ → ℚ, (∀ n, 0 ≤ w n) ∧ (∀ n, (w n : ℝ) < u) ∧
      Tendsto (fun n => (w n : ℝ)) atTop (𝓝 u) := by
  have hlt : ∀ n : ℕ, max (0 : ℝ) (u - 1 / ((n : ℝ) + 1)) < u := by
    intro n
    refine max_lt hu (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
  choose w hw using fun n : ℕ => exists_rat_btwn (hlt n)
  refine ⟨w, ?_, ?_, ?_⟩
  · intro n
    have h1 : (0 : ℝ) ≤ (w n : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) (hw n).1)
    exact_mod_cast h1
  · intro n
    exact_mod_cast (hw n).2
  · have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Tendsto (fun n : ℕ => u - 1 / ((n : ℝ) + 1)) atTop (𝓝 u) := by
      simpa using (tendsto_const_nhds.sub h1)
    have h3 : Tendsto (fun n : ℕ => max (0 : ℝ) (u - 1 / ((n : ℝ) + 1))) atTop (𝓝 u) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds ?_ ?_
      · intro n
        exact le_max_right _ _
      · intro n
        refine max_le hu.le ?_
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds ?_ ?_
    · intro n
      exact (hw n).1.le
    · intro n
      exact (hw n).2.le

/-- Each real regular-time test with `v` replaced by `T(g)` is bounded by `P`
(`paper/generic-type-i.tex`, lines 532--536). -/
theorem ofReal_realTest_le_allHorizonFunctional [Nonempty M]
    (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) {u : ℝ} (hu : 0 ≤ u)
    (huT : ENNReal.ofReal u < maximalTime g.toMetric) :
    ENNReal.ofReal ((1 + u) ^ 2 * curvatureMax g.toMetric u *
      (allHorizonTheta (maximalTime g.toMetric) - allHorizonTheta (ENNReal.ofReal u)))
      ≤ allHorizonFunctional M g := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have h := ofReal_test_le_allHorizonFunctional (M := M) g (u := 0) le_rfl (by simpa using huT)
    simpa using h
  · -- a regular time `b` beyond `u`
    have hb : ∃ b : ℝ, u < b ∧ ENNReal.ofReal b < maximalTime g.toMetric := by
      rcases eq_or_ne (maximalTime g.toMetric) ⊤ with htop | hT
      · exact ⟨u + 1, by linarith, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
      · have hu_t : u < (maximalTime g.toMetric).toReal :=
          (ENNReal.ofReal_lt_iff_lt_toReal hu hT).mp huT
        refine ⟨(u + (maximalTime g.toMetric).toReal) / 2, by linarith, ?_⟩
        exact (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hT).mpr (by linarith)
    obtain ⟨b, hub, hbT⟩ := hb
    have hcontOn := continuousOn_curvatureMax_slab g (le_refl (0 : ℝ)) hbT
    have hmem : Set.Icc (0 : ℝ) b ∈ 𝓝 u := Icc_mem_nhds (by linarith) hub
    have hcontAt : ContinuousAt (fun t : ℝ => curvatureMax g.toMetric t) u :=
      (hcontOn u ⟨hu, le_of_lt hub⟩).continuousAt hmem
    obtain ⟨w, hw0, hwu, hwlim⟩ := exists_rat_seq_below hu_pos
    have hstep : ∀ n, ENNReal.ofReal ((1 + (w n : ℝ)) ^ 2 * curvatureMax g.toMetric (w n : ℝ) *
        (allHorizonTheta (maximalTime g.toMetric) -
          allHorizonTheta (ENNReal.ofReal (w n : ℝ)))) ≤ allHorizonFunctional M g := by
      intro n
      refine ofReal_test_le_allHorizonFunctional (M := M) g (u := w n) (hw0 n) ?_
      have h1 : ENNReal.ofReal (w n : ℝ) < ENNReal.ofReal u :=
        (ENNReal.ofReal_lt_ofReal_iff hu_pos).mpr (hwu n)
      exact lt_trans h1 huT
    have hKlim : Tendsto (fun n => curvatureMax g.toMetric (w n : ℝ)) atTop
        (𝓝 (curvatureMax g.toMetric u)) :=
      hcontAt.tendsto.comp hwlim
    have hθlim : Tendsto (fun n => allHorizonTheta (ENNReal.ofReal (w n : ℝ))) atTop
        (𝓝 (allHorizonTheta (ENNReal.ofReal u))) :=
      tendsto_allHorizonTheta_ofReal_nhds.comp hwlim
    have hreal : Tendsto (fun n => (1 + (w n : ℝ)) ^ 2 * curvatureMax g.toMetric (w n : ℝ) *
        (allHorizonTheta (maximalTime g.toMetric) -
          allHorizonTheta (ENNReal.ofReal (w n : ℝ)))) atTop
        (𝓝 ((1 + u) ^ 2 * curvatureMax g.toMetric u *
          (allHorizonTheta (maximalTime g.toMetric) - allHorizonTheta (ENNReal.ofReal u)))) := by
      have h1 : Tendsto (fun n : ℕ => (1 + (w n : ℝ))) atTop (𝓝 (1 + u)) :=
        tendsto_const_nhds.add hwlim
      have h2 : Tendsto (fun n : ℕ => (1 + (w n : ℝ)) ^ 2) atTop (𝓝 ((1 + u) ^ 2)) :=
        h1.pow 2
      have h3 : Tendsto (fun n : ℕ => allHorizonTheta (maximalTime g.toMetric) -
          allHorizonTheta (ENNReal.ofReal (w n : ℝ))) atTop
          (𝓝 (allHorizonTheta (maximalTime g.toMetric) - allHorizonTheta (ENNReal.ofReal u))) :=
        tendsto_const_nhds.sub hθlim
      exact (h2.mul hKlim).mul h3
    have := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    exact le_of_tendsto this (Eventually.of_forall hstep)


/-- `P` is bounded by the real-time supremum formula
(`paper/generic-type-i.tex`, lines 532--536). -/
theorem allHorizonFunctional_le_realSup
    (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    allHorizonFunctional M g ≤ allHorizonRealSup M g := by
  unfold allHorizonFunctional allHorizonRealSup
  refine iSup_le fun u => iSup_le fun hu => iSup_le fun v => iSup_le fun huv =>
    iSup_le fun hvT => ?_
  have huR : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have huvR : (u : ℝ) < (v : ℝ) := by exact_mod_cast huv
  have hvpos : (0 : ℝ) < (v : ℝ) := lt_of_le_of_lt huR huvR
  have huT : ENNReal.ofReal (u : ℝ) < maximalTime g.toMetric :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hvpos).mpr huvR) hvT.le
  have hAnonneg : 0 ≤ (1 + (u : ℝ)) ^ 2 * curvatureMax g.toMetric (u : ℝ) :=
    mul_nonneg (sq_nonneg _) (curvatureMax_nonneg g.toMetric (u : ℝ))
  have htheta : allHorizonTheta (ENNReal.ofReal (v : ℝ)) ≤
      allHorizonTheta (maximalTime g.toMetric) := allHorizonTheta_mono hvT.le
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (le_iSup_of_le (u : ℝ) (le_iSup_of_le huR (le_iSup_of_le huT le_rfl)))
  refine mul_le_mul_of_nonneg_left ?_ hAnonneg
  linarith

/-- The real-time supremum formula is bounded by `P`
(`paper/generic-type-i.tex`, lines 532--536). -/
theorem realSup_le_allHorizonFunctional [Nonempty M]
    (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    allHorizonRealSup M g ≤ allHorizonFunctional M g := by
  unfold allHorizonRealSup
  refine iSup_le fun u => iSup_le fun hu => iSup_le fun huT =>
    ofReal_realTest_le_allHorizonFunctional g hu huT

/-- The real-time supremum formula for the all-horizon functional
(`paper/generic-type-i.tex`, lines 532--536): rational regular-time tests compute the same
supremum as the real-time formula with `θ(T(g))` in place of `θ(v)`. -/
theorem allHorizonFunctional_eq_realSup_of_nonempty [Nonempty M]
    (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    allHorizonFunctional M g = allHorizonRealSup M g :=
  le_antisymm (allHorizonFunctional_le_realSup g)
    (realSup_le_allHorizonFunctional g)

omit [CompactSpace M] in
/-- On an empty manifold the full Riemann tensor vanishes, so `K_g(t) = 0`. -/
theorem curvatureMax_eq_zero_of_isEmpty (hM : IsEmpty M)
    (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (t : ℝ) :
    curvatureMax g.toMetric t = 0 := by
  unfold curvatureMax
  have hrange : Set.range (curvatureNormAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := M) g.toMetric t) = ∅ := Set.range_eq_empty_iff.mpr hM
  rw [hrange, Real.sSup_empty]

/-- On an empty manifold the all-horizon functional vanishes. -/
theorem allHorizonFunctional_eq_zero_of_isEmpty (hM : IsEmpty M)
    (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    allHorizonFunctional M g = 0 := by
  apply le_antisymm
  · unfold allHorizonFunctional
    refine iSup_le fun u => iSup_le fun hu => iSup_le fun v => iSup_le fun huv =>
      iSup_le fun hvT => ?_
    simp [curvatureMax_eq_zero_of_isEmpty (M := M) hM g]
  · positivity

/-- On an empty manifold the real-time supremum formula vanishes. -/
theorem allHorizonRealSup_eq_zero_of_isEmpty (hM : IsEmpty M)
    (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    allHorizonRealSup M g = 0 := by
  apply le_antisymm
  · unfold allHorizonRealSup
    refine iSup_le fun u => iSup_le fun hu => iSup_le fun huT => ?_
    simp [curvatureMax_eq_zero_of_isEmpty (M := M) hM g]
  · positivity

/-- The real-time supremum formula for the all-horizon functional
(`paper/generic-type-i.tex`, lines 532--536): rational regular-time tests compute the same
supremum as the real-time formula with `θ(T(g))` in place of `θ(v)`.  The empty manifold is
handled separately, where both sides vanish. -/
theorem allHorizonFunctional_eq_realSup
    (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    allHorizonFunctional M g = allHorizonRealSup M g := by
  by_cases hne : Nonempty M
  · exact @allHorizonFunctional_eq_realSup_of_nonempty M _ _ _ _ _ _ hne g
  · have hM : IsEmpty M := not_nonempty_iff.mp hne
    rw [allHorizonFunctional_eq_zero_of_isEmpty hM g,
      allHorizonRealSup_eq_zero_of_isEmpty hM g]



/-- For a finite maximal time, the real-time supremum is infinite exactly at a Type II
singularity (`paper/generic-type-i.tex`, lines 532--536). -/
theorem allHorizonRealSup_eq_top_iff_typeII [Nonempty M]
    (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (hTfin : maximalTime g.toMetric < ⊤) :
    allHorizonRealSup M g = ⊤ ↔ HasTypeIISingularity g.toMetric := by
  let T := maximalTime g.toMetric
  have hTne : T ≠ ⊤ := ne_of_lt hTfin
  have hTpos : 0 < T := maximalTime_pos (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) g.toMetric
  have hτpos : 0 < T.toReal := ENNReal.toReal_pos hTpos.ne' hTne
  have hsup : allHorizonRealSup M g =
      ⨆ (u : ℝ) (_hu : 0 ≤ u) (_huT : ENNReal.ofReal u < T),
        ENNReal.ofReal ((1 + u) ^ 2 * curvatureMax g.toMetric u *
          (allHorizonTheta T - allHorizonTheta (ENNReal.ofReal u))) := by
    unfold allHorizonRealSup
    rfl
  have hterm : ∀ (u : ℝ) (hu : 0 ≤ u),
      ENNReal.ofReal ((1 + u) ^ 2 * curvatureMax g.toMetric u *
        (allHorizonTheta T - allHorizonTheta (ENNReal.ofReal u))) =
      ENNReal.ofReal ((1 + u) * (T.toReal - u) * curvatureMax g.toMetric u /
        (1 + T.toReal)) := by
    intro u hu
    rw [allHorizonTheta_sub_of_ne_top hTne hu]
    congr 1
    have h1 : (1 + T.toReal) ≠ 0 := by positivity
    have h2 : (1 + u) ≠ 0 := by positivity
    field_simp
  constructor
  · intro hP
    unfold HasTypeIISingularity
    refine ⟨hTfin, ?_⟩
    intro C
    rcases lt_or_ge C 0 with hCneg | hCnonneg
    · refine ⟨0, le_rfl, ?_, ?_⟩
      · exact hτpos
      · have hprod : 0 ≤ (T.toReal - 0) * curvatureMax g.toMetric 0 :=
          mul_nonneg (by linarith [ENNReal.toReal_nonneg (a := T)])
            (curvatureMax_nonneg g.toMetric 0)
        linarith
    · have hle : ENNReal.ofReal C < allHorizonRealSup M g := by
        rw [hP]
        exact ENNReal.ofReal_lt_top
      rw [hsup] at hle
      obtain ⟨u, hlt⟩ := lt_iSup_iff.mp hle
      obtain ⟨hu, hlt⟩ := lt_iSup_iff.mp hlt
      obtain ⟨huT, hlt⟩ := lt_iSup_iff.mp hlt
      rw [hterm u hu] at hlt
      have hCle : C < (1 + u) * (T.toReal - u) * curvatureMax g.toMetric u /
          (1 + T.toReal) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hCnonneg).mp hlt
      have huT' : u < T.toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal hu hTne).mp huT
      have hKnonneg : 0 ≤ curvatureMax g.toMetric u := curvatureMax_nonneg g.toMetric u
      have htau : 0 ≤ T.toReal - u := by linarith
      have hFle : (1 + u) * (T.toReal - u) * curvatureMax g.toMetric u /
          (1 + T.toReal) ≤ (T.toReal - u) * curvatureMax g.toMetric u := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + T.toReal)]
        have hcoef : 1 + u ≤ 1 + T.toReal := by linarith
        nlinarith [mul_nonneg htau hKnonneg]
      exact ⟨u, hu, huT', lt_of_lt_of_le hCle hFle⟩
  · intro hII
    unfold HasTypeIISingularity at hII
    rw [hsup, iSup_eq_top]
    intro b hb
    obtain ⟨t, ht0, htT, hlarge⟩ := hII.2 ((b.toReal + 1) * (1 + T.toReal))
    refine ⟨t, ?_⟩
    refine lt_iSup_iff.mpr ⟨ht0, lt_iSup_iff.mpr ⟨?_, ?_⟩⟩
    · rw [← ENNReal.ofReal_toReal hTne]
      exact (ENNReal.ofReal_lt_ofReal_iff hτpos).mpr htT
    · have hb_lt : b < ENNReal.ofReal (b.toReal + 1) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hb.ne_top]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
      have hlarge' : b.toReal + 1 < (T.toReal - t) * curvatureMax g.toMetric t /
          (1 + T.toReal) := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + T.toReal)]
        linarith
      have hmono : (T.toReal - t) * curvatureMax g.toMetric t /
          (1 + T.toReal) ≤
          (1 + t) * (T.toReal - t) * curvatureMax g.toMetric t / (1 + T.toReal) := by
        rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 1 + T.toReal)]
        have hKnonneg : 0 ≤ curvatureMax g.toMetric t := curvatureMax_nonneg g.toMetric t
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ T.toReal - t) hKnonneg]
      have hterm_ge : b.toReal + 1 <
          (1 + t) * (T.toReal - t) * curvatureMax g.toMetric t / (1 + T.toReal) :=
        lt_of_lt_of_le hlarge' hmono
      have hbt : (0 : ℝ) ≤ b.toReal := ENNReal.toReal_nonneg
      refine lt_trans hb_lt ?_
      rw [hterm t ht0]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hterm_ge

/-- The all-horizon functional is infinite exactly on the Bryant-producing metrics
(`paper/generic-type-i.tex`, lines 536--540). -/
theorem allHorizonFunctional_eq_top_iff
    (hCrit1 : ThmCriterionPart1Statement M)
    (hImmortal : ImmortalLinearDecay M)
    (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    allHorizonFunctional M g = ⊤ ↔ HasBryantBlowUp g.toMetric := by
  by_cases hne : Nonempty M
  · rcases eq_or_ne (maximalTime g.toMetric) ⊤ with htop | hTfin
    · have hb : ¬ HasBryantBlowUp g.toMetric := by
        intro h
        exact (ne_of_lt h.maximalTime_lt_top) htop
      refine ⟨?_, fun h => absurd h hb⟩
      intro hP
      obtain ⟨C, hC⟩ := hImmortal g htop
      have hle : allHorizonFunctional M g ≤ ENNReal.ofReal C := by
        rw [allHorizonFunctional_eq_realSup]
        unfold allHorizonRealSup
        refine iSup_le fun u => iSup_le fun hu => iSup_le fun huT => ?_
        have htu : allHorizonTheta (maximalTime g.toMetric) -
            allHorizonTheta (ENNReal.ofReal u) = 1 / (1 + u) := by
          rw [htop, allHorizonTheta_top, allHorizonTheta_ofReal hu]
          field_simp
          ring
        rw [htu]
        have hK : curvatureMax g.toMetric u ≤ C / (u + 1) := hC u hu
        have hmono : (1 + u) ^ 2 * curvatureMax g.toMetric u * (1 / (1 + u)) =
            (1 + u) * curvatureMax g.toMetric u := by
          field_simp
        have hstep : (1 + u) * curvatureMax g.toMetric u ≤ C := by
          have h1 : (0 : ℝ) < 1 + u := by linarith
          calc
            (1 + u) * curvatureMax g.toMetric u ≤ (1 + u) * (C / (u + 1)) :=
              mul_le_mul_of_nonneg_left hK h1.le
            _ = C := by field_simp; ring
        rw [hmono]
        exact ENNReal.ofReal_le_ofReal hstep
      exact absurd hP (ne_of_lt (lt_of_le_of_lt hle ENNReal.ofReal_lt_top))
    · have hTfin' : maximalTime g.toMetric < ⊤ := lt_top_iff_ne_top.mpr hTfin
      have hiff := allHorizonRealSup_eq_top_iff_typeII (M := M) g hTfin'
      constructor
      · intro hP
        rw [allHorizonFunctional_eq_realSup] at hP
        exact (hCrit1 g).mpr (hiff.mp hP)
      · intro hB
        rw [allHorizonFunctional_eq_realSup]
        exact hiff.mpr ((hCrit1 g).mp hB)
  · have hM : IsEmpty M := not_nonempty_iff.mp hne
    have hb : ¬ HasBryantBlowUp g.toMetric := not_hasBryantBlowUp_of_isEmpty g.toMetric
    refine ⟨?_, fun h => absurd h hb⟩
    intro hP
    rw [allHorizonFunctional_eq_zero_of_isEmpty hM g] at hP
    exact (ENNReal.zero_ne_top hP).elim


/-- For a metric with finite maximal time, the all-horizon functional is infinite exactly when
the flow has a Bryant blow-up.  This finite-horizon case does not use the long-time curvature
estimate. -/
theorem allHorizonFunctional_eq_top_iff_of_lt_top
    (hCrit1 : ThmCriterionPart1Statement M)
    (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (hTfin : maximalTime g.toMetric < ⊤) :
    allHorizonFunctional M g = ⊤ ↔ HasBryantBlowUp g.toMetric := by
  by_cases hne : Nonempty M
  · rw [allHorizonFunctional_eq_realSup]
    exact (allHorizonRealSup_eq_top_iff_typeII (M := M) g hTfin).trans
      (hCrit1 g).symm
  · have hM : IsEmpty M := not_nonempty_iff.mp hne
    have hb : ¬ HasBryantBlowUp g.toMetric := not_hasBryantBlowUp_of_isEmpty g.toMetric
    refine ⟨?_, fun h => absurd h hb⟩
    intro hP
    rw [allHorizonFunctional_eq_zero_of_isEmpty hM g] at hP
    exact (ENNReal.zero_ne_top hP).elim

/-- The set where the all-horizon functional is infinite is exactly the Bryant-producing set. -/
theorem allHorizonFunctional_top_set_eq
    (hCrit1 : ThmCriterionPart1Statement M)
    (hImmortal : ImmortalLinearDecay M) :
    {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M | allHorizonFunctional M g = ⊤} =
      {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M | HasBryantBlowUp g.toMetric} := by
  ext g
  exact allHorizonFunctional_eq_top_iff hCrit1 hImmortal g

/-- Quantitative curvature control on a sublevel set `D_m`
(`paper/generic-type-i.tex`, lines 562--575). -/
theorem curvatureMax_le_of_mem_allHorizonSublevel (m : ℕ)
    (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (hg : g ∈ allHorizonSublevel M m) {t : ℝ} (ht0 : 0 ≤ t)
    (htT : ENNReal.ofReal t < maximalTime g.toMetric) :
    curvatureMax g.toMetric t ≤ (m : ℝ) * (1 / (1 + t) +
      if maximalTime g.toMetric = ⊤ then 0
      else 1 / ((maximalTime g.toMetric).toReal - t)) := by
  have hP : allHorizonFunctional M g ≤ (m : ℝ≥0∞) := by
    simpa [allHorizonSublevel] using hg
  let T := maximalTime g.toMetric
  change curvatureMax g.toMetric t ≤ (m : ℝ) * (1 / (1 + t) +
    if T = ⊤ then 0 else 1 / (T.toReal - t))
  by_cases htop : T = ⊤
  · have hle : ENNReal.ofReal ((1 + t) * curvatureMax g.toMetric t) ≤ (m : ℝ≥0∞) := by
      have hterm_le : ENNReal.ofReal ((1 + t) ^ 2 * curvatureMax g.toMetric t *
          (allHorizonTheta T - allHorizonTheta (ENNReal.ofReal t))) ≤
          allHorizonRealSup M g := by
        unfold allHorizonRealSup
        exact le_iSup_of_le t (le_iSup_of_le ht0 (le_iSup_of_le (by simpa [T] using htT)
          le_rfl))
      have hEq : ENNReal.ofReal ((1 + t) ^ 2 * curvatureMax g.toMetric t *
          (allHorizonTheta T - allHorizonTheta (ENNReal.ofReal t))) =
          ENNReal.ofReal ((1 + t) * curvatureMax g.toMetric t) := by
        rw [htop, allHorizonTheta_top, allHorizonTheta_ofReal ht0]
        congr 1
        field_simp
        ring
      rw [hEq, ← allHorizonFunctional_eq_realSup] at hterm_le
      exact le_trans hterm_le hP
    rw [htop]
    simp only [↓reduceIte, add_zero]
    have hm : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.cast_nonneg m
    have hreal : (1 + t) * curvatureMax g.toMetric t ≤ (m : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff hm).mp (by
        simpa [ENNReal.ofReal_natCast] using hle)
    have hpos : (0 : ℝ) < 1 + t := by linarith
    rw [mul_one_div]
    exact (le_div_iff₀ hpos).mpr (by rwa [mul_comm] at hreal)
  · have hTfin : T < ⊤ := lt_top_iff_ne_top.mpr htop
    have hτpos : 0 < T.toReal :=
      ENNReal.toReal_pos (maximalTime_pos (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        g.toMetric).ne' htop
    have htT' : t < T.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal ht0 htop).mp (by simpa [T] using htT)
    have hterm_le : ENNReal.ofReal ((1 + t) * (T.toReal - t) *
        curvatureMax g.toMetric t / (1 + T.toReal)) ≤ (m : ℝ≥0∞) := by
      have hterm_le' : ENNReal.ofReal ((1 + t) ^ 2 * curvatureMax g.toMetric t *
          (allHorizonTheta T - allHorizonTheta (ENNReal.ofReal t))) ≤
          allHorizonRealSup M g := by
        unfold allHorizonRealSup
        exact le_iSup_of_le t (le_iSup_of_le ht0 (le_iSup_of_le (by simpa [T] using htT)
          le_rfl))
      have hEq : ENNReal.ofReal ((1 + t) ^ 2 * curvatureMax g.toMetric t *
          (allHorizonTheta T - allHorizonTheta (ENNReal.ofReal t))) =
          ENNReal.ofReal ((1 + t) * (T.toReal - t) *
            curvatureMax g.toMetric t / (1 + T.toReal)) := by
        rw [allHorizonTheta_sub_of_ne_top htop ht0]
        congr 1
        have h1 : (1 + T.toReal) ≠ 0 := by positivity
        have h2 : (1 + t) ≠ 0 := by positivity
        field_simp
      rw [hEq, ← allHorizonFunctional_eq_realSup] at hterm_le'
      exact le_trans hterm_le' hP
    have hm : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.cast_nonneg m
    have hreal : (1 + t) * (T.toReal - t) * curvatureMax g.toMetric t /
        (1 + T.toReal) ≤ (m : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff hm).mp (by
        simpa [ENNReal.ofReal_natCast] using hterm_le)
    simp only [htop, ↓reduceIte]
    have htau : 0 < T.toReal - t := by linarith
    have hpos : (0 : ℝ) < 1 + t := by linarith
    have hden : (0 : ℝ) < (1 + t) * (T.toReal - t) := mul_pos hpos htau
    have hK : curvatureMax g.toMetric t ≤
        (m : ℝ) * (1 + T.toReal) / ((1 + t) * (T.toReal - t)) := by
      rw [le_div_iff₀ hden]
      have h1 : (0 : ℝ) < 1 + T.toReal := by positivity
      have hmul := (div_le_iff₀ h1).mp hreal
      nlinarith
    have heq : (m : ℝ) * (1 + T.toReal) / ((1 + t) * (T.toReal - t)) =
        (m : ℝ) * (1 / (1 + t) + 1 / (T.toReal - t)) := by
      field_simp
      ring
    rwa [heq] at hK


/-- On a sublevel set `D_m`, every rational regular-time curvature test is bounded by
`m (N + 1)` (`paper/generic-type-i.tex`, lines 532--548). -/
theorem regularTest_le_of_mem_allHorizonSublevel (m N : ℕ)
    (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (hg : g ∈ allHorizonSublevel M m) {u v : ℚ} (hu : 0 ≤ u) (huv : u < v)
    (hvN : (v : ℚ) < N) (hvT : ENNReal.ofReal (v : ℝ) < maximalTime g.toMetric) :
    ((v : ℝ) - (u : ℝ)) * curvatureMax g.toMetric (u : ℝ) ≤ (m : ℝ) * ((N : ℝ) + 1) := by
  have huR : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have huvR : (u : ℝ) < (v : ℝ) := by exact_mod_cast huv
  have hvpos : (0 : ℝ) < (v : ℝ) := lt_of_le_of_lt huR huvR
  have huT : ENNReal.ofReal (u : ℝ) < maximalTime g.toMetric :=
    lt_trans ((ENNReal.ofReal_lt_ofReal_iff hvpos).mpr huvR) hvT
  have hKbound := curvatureMax_le_of_mem_allHorizonSublevel (M := M) m g hg huR huT
  let T := maximalTime g.toMetric
  let d := (v : ℝ) - (u : ℝ)
  have hdpos : 0 < d := by dsimp [d]; linarith
  have hdleN : d ≤ (N : ℝ) := by
    have hvN' : (v : ℝ) ≤ (N : ℝ) := by exact_mod_cast hvN.le
    dsimp [d]
    linarith
  have hKnonneg : 0 ≤ curvatureMax g.toMetric (u : ℝ) := curvatureMax_nonneg g.toMetric (u : ℝ)
  have hmnonneg : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hterm1 : d / (1 + (u : ℝ)) ≤ (N : ℝ) := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + (u : ℝ))]
    nlinarith [mul_nonneg huR (show (0 : ℝ) ≤ (N : ℝ) by positivity)]
  by_cases htop : T = ⊤
  · have hK' : curvatureMax g.toMetric (u : ℝ) ≤ (m : ℝ) * (1 / (1 + (u : ℝ))) := by
      simpa [T, htop] using hKbound
    calc
      d * curvatureMax g.toMetric (u : ℝ) ≤
          d * ((m : ℝ) * (1 / (1 + (u : ℝ)))) :=
        mul_le_mul_of_nonneg_left hK' hdpos.le
      _ = (m : ℝ) * (d / (1 + (u : ℝ))) := by ring
      _ ≤ (m : ℝ) * ((N : ℝ) + 1) := by
        exact mul_le_mul_of_nonneg_left (by linarith) hmnonneg
  · have hTfin : T < ⊤ := lt_top_iff_ne_top.mpr htop
    have hτpos : 0 < T.toReal :=
      ENNReal.toReal_pos (maximalTime_pos (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        g.toMetric).ne' htop
    have hvT' : (v : ℝ) < T.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal hvpos.le htop).mp (by simpa [T] using hvT)
    have hK' : curvatureMax g.toMetric (u : ℝ) ≤
        (m : ℝ) * (1 / (1 + (u : ℝ)) + 1 / (T.toReal - (u : ℝ))) := by
      simpa [T, htop] using hKbound
    have htau_pos : 0 < T.toReal - (u : ℝ) := by linarith
    have hterm2 : d / (T.toReal - (u : ℝ)) ≤ 1 := by
      rw [div_le_one htau_pos]
      dsimp [d]
      linarith
    calc
      d * curvatureMax g.toMetric (u : ℝ) ≤
          d * ((m : ℝ) * (1 / (1 + (u : ℝ)) + 1 / (T.toReal - (u : ℝ)))) :=
        mul_le_mul_of_nonneg_left hK' hdpos.le
      _ = (m : ℝ) * (d / (1 + (u : ℝ)) + d / (T.toReal - (u : ℝ))) := by ring
      _ ≤ (m : ℝ) * ((N : ℝ) + 1) := by
        exact mul_le_mul_of_nonneg_left (by linarith) hmnonneg

/-- The set `W_{N,A}` of metrics with a rational regular-time test of value `> A` is open
(`paper/generic-type-i.tex`, lines 498--516). -/
theorem isOpen_regularTestGtSet (hSmoothDep : SmoothDependenceRegularSlab M)
    (N : ℕ) (A : ℝ) : IsOpen (regularTestGtSet M N A) := by
  rw [isOpen_iff_mem_nhds]
  intro g hg
  simp only [regularTestGtSet, Set.mem_ofPred_eq] at hg
  obtain ⟨u, v, hu, huv, hvN, hvT, hgt⟩ := hg
  have huR : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have huvR : (u : ℝ) < (v : ℝ) := by exact_mod_cast huv
  have hv0 : (0 : ℝ) ≤ (v : ℝ) := le_of_lt (lt_of_le_of_lt huR huvR)
  obtain ⟨W, hW, hgW, hWT, hKcont⟩ := hSmoothDep g (v : ℝ) hv0 hvT
  have hK : ContinuousAt (fun g' : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M =>
      curvatureMax g'.toMetric (u : ℝ)) g := hKcont (u : ℝ) huR huvR.le
  have hprod : ContinuousAt (fun g' : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M =>
      ((v : ℝ) - (u : ℝ)) * curvatureMax g'.toMetric (u : ℝ)) g :=
    hK.const_mul ((v : ℝ) - (u : ℝ))
  have hKopen : {g' : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M |
      A < ((v : ℝ) - (u : ℝ)) * curvatureMax g'.toMetric (u : ℝ)} ∈ 𝓝 g :=
    hprod (isOpen_Ioi.mem_nhds hgt)
  filter_upwards [hW.mem_nhds hgW, hKopen] with g' hg'W hgt'
  exact ⟨u, v, hu, huv, hvN, hWT g' hg'W, hgt'⟩



/-- If all rational regular-time tests up to `N` are unbounded, the all-horizon functional is
infinite. -/
theorem allHorizonFunctional_eq_top_of_forall_regularTestGt (N : ℕ) (hN : 0 < N)
    (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (hW : ∀ m : ℕ, g ∈ regularTestGtSet M N (m : ℝ)) :
    allHorizonFunctional M g = ⊤ := by
  unfold allHorizonFunctional
  rw [iSup_eq_top]
  intro b hb
  obtain ⟨m, hm⟩ := exists_nat_gt ((b.toReal + 1) * ((N : ℝ) + 1))
  have hWm := hW m
  simp only [regularTestGtSet, Set.mem_ofPred_eq] at hWm
  obtain ⟨u, v, hu, huv, hvN, hvT, hgt⟩ := hWm
  have huR : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have huvR : (u : ℝ) < (v : ℝ) := by exact_mod_cast huv
  have hvpos : (0 : ℝ) < (v : ℝ) := lt_of_le_of_lt huR huvR
  have hdpos : (0 : ℝ) < (v : ℝ) - (u : ℝ) := by linarith
  have hKnonneg : 0 ≤ curvatureMax g.toMetric (u : ℝ) := curvatureMax_nonneg g.toMetric (u : ℝ)
  have htheta : allHorizonTheta (ENNReal.ofReal (v : ℝ)) -
      allHorizonTheta (ENNReal.ofReal (u : ℝ)) =
      ((v : ℝ) - (u : ℝ)) / ((1 + (v : ℝ)) * (1 + (u : ℝ))) := by
    simpa [ENNReal.toReal_ofReal hvpos.le] using allHorizonTheta_sub_of_ne_top
      (T := ENNReal.ofReal (v : ℝ)) ENNReal.ofReal_ne_top (u := (u : ℝ)) huR
  have hterm : (1 + (u : ℝ)) ^ 2 * curvatureMax g.toMetric (u : ℝ) *
      (allHorizonTheta (ENNReal.ofReal (v : ℝ)) -
        allHorizonTheta (ENNReal.ofReal (u : ℝ))) =
      (1 + (u : ℝ)) * ((v : ℝ) - (u : ℝ)) *
        curvatureMax g.toMetric (u : ℝ) / (1 + (v : ℝ)) := by
    rw [htheta]
    have h1 : (1 + (v : ℝ)) ≠ 0 := by positivity
    have h2 : (1 + (u : ℝ)) ≠ 0 := by positivity
    field_simp
  have hleprod : (1 + (u : ℝ)) * ((v : ℝ) - (u : ℝ)) *
        curvatureMax g.toMetric (u : ℝ) / (1 + (v : ℝ)) ≤
      ((v : ℝ) - (u : ℝ)) * curvatureMax g.toMetric (u : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + (v : ℝ))]
    have hcoef : 1 + (u : ℝ) ≤ 1 + (v : ℝ) := by linarith
    nlinarith [mul_nonneg hdpos.le hKnonneg]
  have hterm_ge : (m : ℝ) / ((N : ℝ) + 1) ≤
      (1 + (u : ℝ)) * ((v : ℝ) - (u : ℝ)) *
        curvatureMax g.toMetric (u : ℝ) / (1 + (v : ℝ)) := by
    have hdK : 0 ≤ ((v : ℝ) - (u : ℝ)) * curvatureMax g.toMetric (u : ℝ) :=
      mul_nonneg hdpos.le hKnonneg
    calc
      (m : ℝ) / ((N : ℝ) + 1) ≤
          (((v : ℝ) - (u : ℝ)) * curvatureMax g.toMetric (u : ℝ)) / ((N : ℝ) + 1) := by
        gcongr
      _ ≤ (1 + (u : ℝ)) * ((v : ℝ) - (u : ℝ)) *
            curvatureMax g.toMetric (u : ℝ) / (1 + (v : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)
          (by positivity : (0 : ℝ) < 1 + (v : ℝ))]
        have hcoefu : 1 ≤ 1 + (u : ℝ) := by linarith
        have hvN' : (v : ℝ) < (N : ℝ) := by exact_mod_cast hvN
        have h1v : 1 + (v : ℝ) ≤ (N : ℝ) + 1 := by linarith
        have hstep1 : ((v : ℝ) - (u : ℝ)) * curvatureMax g.toMetric (u : ℝ) *
            (1 + (v : ℝ)) ≤ ((v : ℝ) - (u : ℝ)) * curvatureMax g.toMetric (u : ℝ) *
              ((N : ℝ) + 1) := by
          exact mul_le_mul_of_nonneg_left h1v hdK
        have hNN : 0 ≤ ((v : ℝ) - (u : ℝ)) * curvatureMax g.toMetric (u : ℝ) *
            ((N : ℝ) + 1) := mul_nonneg hdK (by positivity)
        nlinarith [hstep1, hNN, hcoefu]
  have hterm_gt : b.toReal + 1 < (1 + (u : ℝ)) * ((v : ℝ) - (u : ℝ)) *
      curvatureMax g.toMetric (u : ℝ) / (1 + (v : ℝ)) := by
    have hmdiv : b.toReal + 1 < (m : ℝ) / ((N : ℝ) + 1) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      linarith
    exact lt_of_lt_of_le hmdiv hterm_ge
  refine ⟨u, lt_iSup_iff.mpr ⟨hu, lt_iSup_iff.mpr ⟨v, lt_iSup_iff.mpr ⟨huv,
    lt_iSup_iff.mpr ⟨hvT, ?_⟩⟩⟩⟩⟩
  rw [hterm]
  have hbt : (0 : ℝ) ≤ b.toReal := ENNReal.toReal_nonneg
  have hb_lt : b < ENNReal.ofReal (b.toReal + 1) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hb.ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  refine lt_trans hb_lt ?_
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hbt])).mpr hterm_gt


/-- If the finite-horizon all-horizon functional is infinite, then every rational threshold is
attained by a regular-time curvature test below `N`, provided the singular time is at most `N`. -/
theorem regularTestGtSet_of_allHorizonFunctional_eq_top
    (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) {N : ℕ} (hN : 0 < N)
    (hTle : maximalTime g.toMetric ≤ (N : ℝ≥0∞))
    (hP : allHorizonFunctional M g = ⊤) (m : ℕ) :
    g ∈ regularTestGtSet M N (m : ℝ) := by
  have hle : ENNReal.ofReal ((m : ℝ) + 1) < allHorizonFunctional M g := by
    rw [hP]
    exact ENNReal.ofReal_lt_top
  unfold allHorizonFunctional at hle
  obtain ⟨u, hlt⟩ := lt_iSup_iff.mp hle
  obtain ⟨hu, hlt⟩ := lt_iSup_iff.mp hlt
  obtain ⟨v, hlt⟩ := lt_iSup_iff.mp hlt
  obtain ⟨huv, hlt⟩ := lt_iSup_iff.mp hlt
  obtain ⟨hvT, hlt⟩ := lt_iSup_iff.mp hlt
  have huR : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have huvR : (u : ℝ) < (v : ℝ) := by exact_mod_cast huv
  have hvpos : (0 : ℝ) < (v : ℝ) := lt_of_le_of_lt huR huvR
  have hdpos : (0 : ℝ) < (v : ℝ) - (u : ℝ) := by linarith
  have hKnonneg : 0 ≤ curvatureMax g.toMetric (u : ℝ) := curvatureMax_nonneg g.toMetric (u : ℝ)
  have hmp : (m : ℝ) + 1 < (1 + (u : ℝ)) ^ 2 * curvatureMax g.toMetric (u : ℝ) *
      (allHorizonTheta (ENNReal.ofReal (v : ℝ)) -
        allHorizonTheta (ENNReal.ofReal (u : ℝ))) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hlt
  have htheta : allHorizonTheta (ENNReal.ofReal (v : ℝ)) -
      allHorizonTheta (ENNReal.ofReal (u : ℝ)) =
      ((v : ℝ) - (u : ℝ)) / ((1 + (v : ℝ)) * (1 + (u : ℝ))) := by
    simpa [ENNReal.toReal_ofReal hvpos.le] using allHorizonTheta_sub_of_ne_top
      (T := ENNReal.ofReal (v : ℝ)) ENNReal.ofReal_ne_top (u := (u : ℝ)) huR
  have htheta_eq : (1 + (u : ℝ)) ^ 2 * curvatureMax g.toMetric (u : ℝ) *
      (allHorizonTheta (ENNReal.ofReal (v : ℝ)) -
        allHorizonTheta (ENNReal.ofReal (u : ℝ))) =
      (1 + (u : ℝ)) * ((v : ℝ) - (u : ℝ)) *
        curvatureMax g.toMetric (u : ℝ) / (1 + (v : ℝ)) := by
    rw [htheta]
    have h1 : (1 + (v : ℝ)) ≠ 0 := by positivity
    have h2 : (1 + (u : ℝ)) ≠ 0 := by positivity
    field_simp
  have hFle : (1 + (u : ℝ)) * ((v : ℝ) - (u : ℝ)) *
        curvatureMax g.toMetric (u : ℝ) / (1 + (v : ℝ)) ≤
      ((v : ℝ) - (u : ℝ)) * curvatureMax g.toMetric (u : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + (v : ℝ))]
    have hcoef : 1 + (u : ℝ) ≤ 1 + (v : ℝ) := by linarith
    nlinarith [mul_nonneg hdpos.le hKnonneg]
  have hgt : (m : ℝ) < ((v : ℝ) - (u : ℝ)) * curvatureMax g.toMetric (u : ℝ) := by
    have := hmp
    rw [htheta_eq] at this
    linarith
  have hvNreal : (v : ℝ) < (N : ℝ) := by
    have hvT' : ENNReal.ofReal (v : ℝ) < (N : ℝ≥0∞) := lt_of_lt_of_le hvT hTle
    exact (ENNReal.ofReal_lt_natCast hN.ne').mp hvT'
  have hvN : (v : ℚ) < N := by exact_mod_cast hvNreal
  simp only [regularTestGtSet, Set.mem_ofPred_eq]
  exact ⟨u, v, hu, huv, hvN, hvT, hgt⟩


/-- The set of metrics producing a Bryant blow-up by time `N` is the intersection of the open
regular-test sets `W_{N,m}` (`paper/generic-type-i.tex`, line 342). -/
theorem bryantBlowUpByTime_eq_iInter_regularTestGtSet
    (hCrit1 : ThmCriterionPart1Statement M) {N : ℕ} (hN : 0 < N) :
    bryantBlowUpByTime M N = ⋂ m : ℕ, regularTestGtSet M N (m : ℝ) := by
  by_cases hne : Nonempty M
  · ext g
    constructor
    · intro hg
      rw [Set.mem_iInter]
      intro m
      exact regularTestGtSet_of_allHorizonFunctional_eq_top g hN hg.2
        ((allHorizonFunctional_eq_top_iff_of_lt_top hCrit1 g
          hg.1.maximalTime_lt_top).mpr hg.1) m
    · intro hg
      rw [Set.mem_iInter] at hg
      have hTle : maximalTime g.toMetric ≤ (N : ℝ≥0∞) := by
        by_contra hNT
        have hNT' : (N : ℝ≥0∞) < maximalTime g.toMetric := lt_of_not_ge hNT
        have hNreal : ENNReal.ofReal (N : ℝ) < maximalTime g.toMetric := by
          simpa using hNT'
        have hcont : ContinuousOn (fun t : ℝ => curvatureMax g.toMetric t)
            (Set.Icc 0 (N : ℝ)) :=
          continuousOn_curvatureMax_slab (M := M) g (by positivity) hNreal
        have hbdd := isCompact_Icc.bddAbove_image hcont
        obtain ⟨C, hC⟩ := hbdd
        obtain ⟨m, hm⟩ := exists_nat_gt ((N : ℝ) * max C 0)
        have hWm := hg m
        simp only [regularTestGtSet, Set.mem_ofPred_eq] at hWm
        obtain ⟨u, v, hu, huv, hvN, hvT, hgt⟩ := hWm
        have huR : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
        have huvR : (u : ℝ) < (v : ℝ) := by exact_mod_cast huv
        have hvNreal : (v : ℝ) < (N : ℝ) := by exact_mod_cast hvN
        have huIcc : (u : ℝ) ∈ Set.Icc 0 (N : ℝ) := ⟨huR, by linarith⟩
        have hKu : curvatureMax g.toMetric (u : ℝ) ≤ C :=
          hC ⟨u, huIcc, rfl⟩
        have hKnonneg : 0 ≤ curvatureMax g.toMetric (u : ℝ) :=
          curvatureMax_nonneg g.toMetric (u : ℝ)
        have hdpos : 0 < (v : ℝ) - (u : ℝ) := by linarith
        have hdleN : (v : ℝ) - (u : ℝ) ≤ (N : ℝ) := by linarith
        have hKle : curvatureMax g.toMetric (u : ℝ) ≤ max C 0 :=
          le_trans hKu (le_max_left C 0)
        have h1 : ((v : ℝ) - (u : ℝ)) * curvatureMax g.toMetric (u : ℝ) ≤
            (N : ℝ) * curvatureMax g.toMetric (u : ℝ) :=
          mul_le_mul_of_nonneg_right hdleN hKnonneg
        have h2 : (N : ℝ) * curvatureMax g.toMetric (u : ℝ) ≤
            (N : ℝ) * max C 0 :=
          mul_le_mul_of_nonneg_left hKle (by positivity)
        linarith
      have hTfin : maximalTime g.toMetric < ⊤ :=
        lt_of_le_of_lt hTle (by simp)
      have hP := allHorizonFunctional_eq_top_of_forall_regularTestGt N hN g fun m => hg m
      exact ⟨(allHorizonFunctional_eq_top_iff_of_lt_top hCrit1 g hTfin).mp hP, hTle⟩
  · have hM : IsEmpty M := not_nonempty_iff.mp hne
    ext g
    constructor
    · intro hg
      exact absurd hg.1 (not_hasBryantBlowUp_of_isEmpty g.toMetric)
    · intro hg
      rw [Set.mem_iInter] at hg
      have hW0 := hg 0
      simp only [regularTestGtSet, Set.mem_ofPred_eq] at hW0
      obtain ⟨u, v, hu, huv, hvN, hvT, hgt⟩ := hW0
      have hK : curvatureMax g.toMetric (u : ℝ) = 0 :=
        curvatureMax_eq_zero_of_isEmpty hM g (u : ℝ)
      rw [hK, mul_zero] at hgt
      exact absurd hgt (not_lt_of_ge (by norm_num))


/-- Part 2 of `thm:criterion` (`paper/generic-type-i.tex`, lines 336--341), from Part 1 and the
regular-time smooth-dependence property. -/
private theorem thmCriterionPart2_of_crit1_smoothDep_aux
    (hCrit1 : ThmCriterionPart1Statement M)
    (hSmoothDep : SmoothDependenceRegularSlab M) :
    ThmCriterionPart2Statement M := by
  unfold ThmCriterionPart2Statement
  constructor
  · intro hMeagre N hN U hU hUne
    have hBN : IsMeagre (bryantBlowUpByTime M N) :=
      hMeagre.mono Set.inter_subset_left
    have hBN' : IsMeagre
        ((⋃ m : ℕ, (regularTestGtSet M N (m : ℝ))ᶜ)ᶜ) := by
      rw [bryantBlowUpByTime_eq_iInter_regularTestGtSet hCrit1 hN] at hBN
      simpa [Set.compl_iUnion] using hBN
    have hclosed : ∀ m : ℕ, IsClosed ((regularTestGtSet M N (m : ℝ))ᶜ) :=
      fun m => (isOpen_regularTestGtSet (M := M) hSmoothDep N (m : ℝ)).isClosed_compl
    have hDense : Dense (⋃ m : ℕ,
        interior ((regularTestGtSet M N (m : ℝ))ᶜ)) :=
      (isMeagre_compl_iUnion_iff_dense hclosed).mp hBN'
    obtain ⟨x, hxU, hxUnion⟩ := hDense.inter_open_nonempty U hU hUne
    obtain ⟨m, hxint⟩ := Set.mem_iUnion.mp hxUnion
    refine ⟨U ∩ interior ((regularTestGtSet M N (m : ℝ))ᶜ), ?_, ?_, ?_, (m : ℝ), ?_⟩
    · exact hU.inter isOpen_interior
    · exact ⟨x, hxU, hxint⟩
    · exact Set.inter_subset_left
    · intro g hg u v hu huv hvN hvT
      by_contra hgt
      have hgW : g ∈ regularTestGtSet M N (m : ℝ) :=
        ⟨u, v, hu, huv, hvN, hvT, lt_of_not_ge hgt⟩
      exact (interior_subset hg.2) hgW
  · intro hRHS
    have hNmeagre : ∀ N : ℕ, 0 < N → IsMeagre (bryantBlowUpByTime M N) := by
      intro N hN
      have hDense : Dense (⋃ m : ℕ,
          interior ((regularTestGtSet M N (m : ℝ))ᶜ)) := by
        rw [dense_iff_inter_open]
        intro U hU hUne
        obtain ⟨V, hV, hVne, hVU, C, hC⟩ := hRHS N hN U hU hUne
        obtain ⟨m, hm⟩ := exists_nat_gt C
        have hVsub : V ⊆ (regularTestGtSet M N (m : ℝ))ᶜ := by
          intro g hgV
          rw [Set.mem_compl_iff]
          intro hgW
          obtain ⟨u, v, hu, huv, hvN, hvT, hgt⟩ := hgW
          have hle := hC g hgV u v hu huv hvN hvT
          linarith
        exact ⟨Classical.choose hVne, hVU (Classical.choose_spec hVne),
          Set.mem_iUnion.mpr ⟨m, interior_maximal hVsub hV
            (Classical.choose_spec hVne)⟩⟩
      have hclosed : ∀ m : ℕ, IsClosed ((regularTestGtSet M N (m : ℝ))ᶜ) :=
        fun m => (isOpen_regularTestGtSet (M := M) hSmoothDep N (m : ℝ)).isClosed_compl
      have hN' : IsMeagre ((⋃ m : ℕ, (regularTestGtSet M N (m : ℝ))ᶜ)ᶜ) :=
        (isMeagre_compl_iUnion_iff_dense hclosed).mpr hDense
      have hBN : IsMeagre (bryantBlowUpByTime M N) := by
        rw [bryantBlowUpByTime_eq_iInter_regularTestGtSet hCrit1 hN]
        simpa [Set.compl_iUnion] using hN'
      exact hBN
    have hcover : {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M | HasBryantBlowUp g.toMetric} ⊆
        ⋃ N : ℕ, bryantBlowUpByTime M (N + 1) := by
      intro g hg
      have hTfin : maximalTime g.toMetric < ⊤ := hg.maximalTime_lt_top
      obtain ⟨n, hn⟩ := exists_nat_gt (maximalTime g.toMetric).toReal
      refine Set.mem_iUnion.mpr ⟨n, hg, ?_⟩
      have hle : maximalTime g.toMetric ≤ ((n + 1 : ℕ) : ℝ≥0∞) := by
        calc
          maximalTime g.toMetric = ENNReal.ofReal (maximalTime g.toMetric).toReal :=
            (ENNReal.ofReal_toReal (ne_of_lt hTfin)).symm
          _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) := by
            have hle_real : (maximalTime g.toMetric).toReal ≤ (n : ℝ) + 1 := by
              linarith
            calc
              ENNReal.ofReal (maximalTime g.toMetric).toReal ≤
                  ENNReal.ofReal ((n : ℝ) + 1) := ENNReal.ofReal_le_ofReal hle_real
              _ = ((n + 1 : ℕ) : ℝ≥0∞) := by
                rw [ENNReal.ofReal_add (by positivity) (by norm_num)]
                simp [Nat.cast_succ]
      simpa using hle
    exact (isMeagre_iUnion fun N => hNmeagre (N + 1) (Nat.succ_pos N)).mono hcover


omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M] in
/-- Part 2 of `thm:criterion` (`paper/generic-type-i.tex`, lines 336--341), from Part 1 and the
regular-time smooth-dependence property. -/
theorem thmCriterionPart2_of_crit1_smoothDep
    (hCrit1 : ThmCriterionPart1Statement M)
    (hSmoothDep : SmoothDependenceRegularSlab M) :
    ThmCriterionPart2Statement M := by
  have hOne : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  exact @thmCriterionPart2_of_crit1_smoothDep_aux M _ _ _ _ _ hOne hCrit1 hSmoothDep

/-- Part 3 of `thm:criterion` (`paper/generic-type-i.tex`, line 342), from Parts 1--2 and the
regular-time smooth-dependence property. -/
private theorem thmCriterionPart3_of_crit1_smoothDep_aux
    (hCrit1 : ThmCriterionPart1Statement M)
    (hSmoothDep : SmoothDependenceRegularSlab M) :
    ThmCriterionPart3Statement M := by
  intro hnotMeagre
  have hPart2 := thmCriterionPart2_of_crit1_smoothDep (M := M) hCrit1 hSmoothDep
  unfold ThmCriterionPart2Statement at hPart2
  have hnotRHS : ¬ (∀ (N : ℕ), 0 < N →
      ∀ (U : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)), IsOpen U → U.Nonempty →
        ∃ (V : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
          ∃ C : ℝ, ∀ g ∈ V, ∀ (u v : ℚ),
            0 ≤ u → u < v → (v : ℚ) < N → ENNReal.ofReal (v : ℝ) < maximalTime g.toMetric →
              ((v : ℝ) - (u : ℝ)) * curvatureMax g.toMetric (u : ℝ) ≤ C) :=
    fun hR => hnotMeagre (hPart2.mpr hR)
  push Not at hnotRHS
  obtain ⟨N, hN, U, hU, hUne, hbad⟩ := hnotRHS
  refine ⟨N, hN, U, hU, hUne, ?_, ?_, ?_⟩
  · have hWopen : ∀ A : ℝ, IsOpen ((Subtype.val : U → Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ⁻¹'
        regularTestGtSet M N A) := fun A =>
      (isOpen_regularTestGtSet (M := M) hSmoothDep N A).preimage continuous_subtype_val
    have hWdense : ∀ A : ℝ, Dense ((Subtype.val : U →
        Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ⁻¹' regularTestGtSet M N A) := by
      intro A
      rw [dense_iff_inter_open]
      intro O hO hOne
      have hVopen : IsOpen ((Subtype.val : U → Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) '' O) :=
        hU.isOpenEmbedding_subtypeVal.isOpenMap O hO
      have hVne : ((Subtype.val : U → Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) '' O).Nonempty :=
        hOne.image _
      have hVsub : ((Subtype.val : U → Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) '' O) ⊆ U := by
        rintro y ⟨x, hx, rfl⟩
        exact x.2
      obtain ⟨g, hgV, u, v, hu, huv, hvN, hvT, hgt⟩ := hbad _ hVopen hVne hVsub A
      obtain ⟨x, hxO, rfl⟩ := hgV
      exact ⟨x, hxO, u, v, hu, huv, hvN, hvT, hgt⟩
    rw [bryantBlowUpByTime_eq_iInter_regularTestGtSet hCrit1 hN]
    rw [Set.preimage_iInter]
    exact IsGδ.iInter fun m : ℕ => (hWopen (m : ℝ)).isGδ
  · have hWopen : ∀ A : ℝ, IsOpen ((Subtype.val : U → Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ⁻¹'
        regularTestGtSet M N A) := fun A =>
      (isOpen_regularTestGtSet (M := M) hSmoothDep N A).preimage continuous_subtype_val
    have hWdense : ∀ A : ℝ, Dense ((Subtype.val : U →
        Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ⁻¹' regularTestGtSet M N A) := by
      intro A
      rw [dense_iff_inter_open]
      intro O hO hOne
      have hVopen : IsOpen ((Subtype.val : U → Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) '' O) :=
        hU.isOpenEmbedding_subtypeVal.isOpenMap O hO
      have hVne : ((Subtype.val : U → Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) '' O).Nonempty :=
        hOne.image _
      have hVsub : ((Subtype.val : U → Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) '' O) ⊆ U := by
        rintro y ⟨x, hx, rfl⟩
        exact x.2
      obtain ⟨g, hgV, u, v, hu, huv, hvN, hvT, hgt⟩ := hbad _ hVopen hVne hVsub A
      obtain ⟨x, hxO, rfl⟩ := hgV
      exact ⟨x, hxO, u, v, hu, huv, hvN, hvT, hgt⟩
    have hBaire : BaireSpace U := @IsOpen.baireSpace (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) _ _ U hU
    rw [bryantBlowUpByTime_eq_iInter_regularTestGtSet hCrit1 hN]
    rw [Set.preimage_iInter]
    exact dense_iInter_of_isOpen_nat (fun m => hWopen (m : ℝ)) (fun m => hWdense (m : ℝ))
  · intro A
    exact ⟨(isOpen_regularTestGtSet (M := M) hSmoothDep N A).preimage continuous_subtype_val,
      by
        rw [dense_iff_inter_open]
        intro O hO hOne
        have hVopen : IsOpen ((Subtype.val : U → Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) '' O) :=
          hU.isOpenEmbedding_subtypeVal.isOpenMap O hO
        have hVne : ((Subtype.val : U → Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) '' O).Nonempty :=
          hOne.image _
        have hVsub : ((Subtype.val : U → Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) '' O) ⊆ U := by
          rintro y ⟨x, hx, rfl⟩
          exact x.2
        obtain ⟨g, hgV, u, v, hu, huv, hvN, hvT, hgt⟩ := hbad _ hVopen hVne hVsub A
        obtain ⟨x, hxO, rfl⟩ := hgV
        exact ⟨x, hxO, u, v, hu, huv, hvN, hvT, hgt⟩⟩


omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M] in
/-- Part 3 of `thm:criterion` (`paper/generic-type-i.tex`, line 342), from Parts 1--2 and the
regular-time smooth-dependence property. -/
theorem thmCriterionPart3_of_crit1_smoothDep
    (hCrit1 : ThmCriterionPart1Statement M)
    (hSmoothDep : SmoothDependenceRegularSlab M) :
    ThmCriterionPart3Statement M := by
  have hOne : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  exact @thmCriterionPart3_of_crit1_smoothDep_aux M _ _ _ _ _ hOne hCrit1 hSmoothDep

/-- The quantitative sublevel bound implies, at a regular time with positive curvature, the
`θ`-estimate used for continuity of the maximal time
(`paper/generic-type-i.tex`, lines 562--575). -/
theorem allHorizonTheta_sub_le_of_mem_sublevel (m : ℕ)
    (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (hg : g ∈ allHorizonSublevel M m) {t : ℝ} (ht0 : 0 ≤ t)
    (htT : ENNReal.ofReal t < maximalTime g.toMetric)
    (hKpos : 0 < curvatureMax g.toMetric t) :
    allHorizonTheta (maximalTime g.toMetric) - allHorizonTheta (ENNReal.ofReal t) ≤
      (m : ℝ) / ((1 + t) ^ 2 * curvatureMax g.toMetric t) := by
  have hKbound := curvatureMax_le_of_mem_allHorizonSublevel (M := M) m g hg ht0 htT
  let T := maximalTime g.toMetric
  have hpos : 0 < 1 + t := by linarith
  by_cases htop : T = ⊤
  · have hK' : curvatureMax g.toMetric t ≤ (m : ℝ) * (1 / (1 + t)) := by
      simpa [T, htop] using hKbound
    have hdiff : allHorizonTheta T - allHorizonTheta (ENNReal.ofReal t) = 1 / (1 + t) := by
      rw [htop, allHorizonTheta_top, allHorizonTheta_ofReal ht0]
      field_simp
      ring
    rw [hdiff]
    have hmul : (1 + t) * curvatureMax g.toMetric t ≤ (m : ℝ) := by
      calc
        (1 + t) * curvatureMax g.toMetric t ≤ (1 + t) * ((m : ℝ) * (1 / (1 + t))) :=
          mul_le_mul_of_nonneg_left hK' hpos.le
        _ = (m : ℝ) := by field_simp
    rw [div_le_div_iff₀ hpos (mul_pos (pow_pos hpos 2) hKpos)]
    nlinarith [mul_nonneg (sq_nonneg (1 + t)) hKpos.le]
  · have hTfin : T < ⊤ := lt_top_iff_ne_top.mpr htop
    have hτpos : 0 < T.toReal :=
      ENNReal.toReal_pos (maximalTime_pos (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        g.toMetric).ne' htop
    have htT' : t < T.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal ht0 htop).mp (by simpa [T] using htT)
    have hK' : curvatureMax g.toMetric t ≤
        (m : ℝ) * (1 / (1 + t) + 1 / (T.toReal - t)) := by
      simpa [T, htop] using hKbound
    have htau : 0 < T.toReal - t := by linarith
    have hmul : (1 + t) * (T.toReal - t) * curvatureMax g.toMetric t ≤
        (m : ℝ) * (1 + T.toReal) := by
      have h := mul_le_mul_of_nonneg_left hK' (mul_nonneg hpos.le htau.le)
      calc
        (1 + t) * (T.toReal - t) * curvatureMax g.toMetric t ≤
            (1 + t) * (T.toReal - t) *
              ((m : ℝ) * (1 / (1 + t) + 1 / (T.toReal - t))) := h
        _ = (m : ℝ) * (1 + T.toReal) := by
          field_simp
          ring
    have hdiff : allHorizonTheta T - allHorizonTheta (ENNReal.ofReal t) =
        (T.toReal - t) / ((1 + T.toReal) * (1 + t)) :=
      allHorizonTheta_sub_of_ne_top htop ht0
    rw [hdiff]
    rw [div_le_div_iff₀ (mul_pos (by linarith : (0 : ℝ) < 1 + T.toReal) hpos)
      (mul_pos (pow_pos hpos 2) hKpos)]
    nlinarith [hmul]

section MaximalTimeContinuity

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]

/-- Given `b < T`, there is a nonnegative real `t` with `b < ofReal t < T`. -/
theorem exists_real_between_lt {b T : ℝ≥0∞} (hbT : b < T) :
    ∃ t : ℝ, 0 ≤ t ∧ b < ENNReal.ofReal t ∧ ENNReal.ofReal t < T := by
  rcases eq_or_ne T ⊤ with rfl | hT
  · refine ⟨b.toReal + 1, by positivity, ?_, ENNReal.ofReal_lt_top⟩
    conv_lhs => rw [← ENNReal.ofReal_toReal (ne_of_lt hbT)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  · have hbne : b ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hbT le_top)
    have hTpos : 0 < T := lt_of_le_of_lt (zero_le : (0 : ℝ≥0∞) ≤ b) hbT
    have hTrealpos : 0 < T.toReal := ENNReal.toReal_pos hTpos.ne' hT
    have hbT' : b.toReal < T.toReal := (ENNReal.toReal_lt_toReal hbne hT).mpr hbT
    refine ⟨(b.toReal + T.toReal) / 2, by positivity, ?_, ?_⟩
    · conv_lhs => rw [← ENNReal.ofReal_toReal hbne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    · rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hT]
      linarith

end MaximalTimeContinuity

section MaximalTimeContinuity

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]

theorem continuous_maximalTime_sublevel_nonempty [Nonempty M]
    (hSmoothDep : SmoothDependenceRegularSlab M) (m : ℕ) :
    Continuous (fun g : allHorizonSublevel M m => maximalTime g.1.toMetric) := by
  rw [continuous_iff_seqContinuous]
  intro u g hug
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨t, ht0, hbt, htT⟩ := exists_real_between_lt hb
    have hO : IsOpen {g' : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M |
        ENNReal.ofReal t < maximalTime g'.toMetric} :=
      isOpen_maximalTime_gt (M := M) hSmoothDep ht0
    have hval : Tendsto (fun n => (u n).1) atTop (𝓝 g.1) :=
      (continuous_subtype_val.tendsto g).comp hug
    filter_upwards [hval.eventually (hO.mem_nhds htT)] with n hn
    exact lt_trans hbt hn
  · intro b hb
    by_cases hbtop : b = ⊤
    · subst b
      have hTfin : maximalTime g.1.toMetric < ⊤ := hb
      obtain ⟨t, ht0, htTreal, hKgt⟩ :=
        curvatureMax_unbounded_of_maximalTime_lt_top (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (M := M) g.1.toMetric (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
          hTfin (m : ℝ)
      have hτpos : 0 < (maximalTime g.1.toMetric).toReal :=
        ENNReal.toReal_pos
          (maximalTime_pos (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) g.1.toMetric).ne'
          (ne_of_lt hTfin)
      have htT : ENNReal.ofReal t < maximalTime g.1.toMetric :=
        (ENNReal.ofReal_lt_iff_lt_toReal ht0 (ne_of_lt hTfin)).mpr htTreal
      obtain ⟨W, hW, hgW, hWT, hKcont⟩ := hSmoothDep g.1 t ht0 htT
      have hKcontAt := hKcont t ht0 le_rfl
      have hKopen : {g' : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M |
          (m : ℝ) < curvatureMax g'.toMetric t} ∈ 𝓝 g.1 :=
        hKcontAt (isOpen_Ioi.mem_nhds hKgt)
      have hval : Tendsto (fun n => (u n).1) atTop (𝓝 g.1) :=
        (continuous_subtype_val.tendsto g).comp hug
      filter_upwards [hval.eventually (hW.mem_nhds hgW), hval.eventually hKopen]
        with n hWn hKn
      refine lt_top_iff_ne_top.mpr ?_
      intro htopn
      have htopn' : maximalTime (u n).1.toMetric = ⊤ := by
        simpa [Function.comp_def] using htopn
      have hquant := curvatureMax_le_of_mem_allHorizonSublevel (M := M) m (u n).1 (u n).2
        ht0 (by rw [htopn']; exact ENNReal.ofReal_lt_top)
      have hquant' : curvatureMax (u n).1.toMetric t ≤ (m : ℝ) * (1 / (1 + t)) := by
        simpa [htopn', one_div, add_zero] using hquant
      have hmnonneg : (0 : ℝ) ≤ (m : ℝ) := by positivity
      have hfrac : 1 / (1 + t) ≤ 1 := by
        rw [div_le_one (by linarith : (0 : ℝ) < 1 + t)]
        linarith
      have hle : (m : ℝ) * (1 / (1 + t)) ≤ (m : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hfrac hmnonneg
      linarith
    · have hbne : b ≠ ⊤ := hbtop
      have hTfin : maximalTime g.1.toMetric < ⊤ := lt_trans hb (lt_top_iff_ne_top.mpr hbtop)
      have hτpos : 0 < (maximalTime g.1.toMetric).toReal :=
        ENNReal.toReal_pos
          (maximalTime_pos (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) g.1.toMetric).ne'
          (ne_of_lt hTfin)
      have hTb : allHorizonTheta (maximalTime g.1.toMetric) < allHorizonTheta b :=
        allHorizonTheta_strictMono hb
      let δ : ℝ := allHorizonTheta b - allHorizonTheta (maximalTime g.1.toMetric)
      have hδpos : 0 < δ := sub_pos.mpr hTb
      have hcontθ : Tendsto (fun r : ℝ => allHorizonTheta (ENNReal.ofReal r))
          (𝓝 (maximalTime g.1.toMetric).toReal)
          (𝓝 (allHorizonTheta (maximalTime g.1.toMetric))) := by
        have := tendsto_allHorizonTheta_ofReal_nhds
          (a := (maximalTime g.1.toMetric).toReal)
        simpa [ENNReal.ofReal_toReal (ne_of_lt hTfin)] using this
      have hev : ∀ᶠ r in 𝓝 (maximalTime g.1.toMetric).toReal,
          allHorizonTheta (maximalTime g.1.toMetric) - δ / 2 <
            allHorizonTheta (ENNReal.ofReal r) :=
        hcontθ.eventually (Ioi_mem_nhds (by linarith))
      obtain ⟨ε0, hε0, hball⟩ := Metric.mem_nhds_iff.mp hev
      let η : ℝ := min (ε0 / 2) ((maximalTime g.1.toMetric).toReal / 2)
      have hηpos : 0 < η := lt_min (by positivity) (by positivity)
      let t0 : ℝ := (maximalTime g.1.toMetric).toReal - η
      have ht0lt : t0 < (maximalTime g.1.toMetric).toReal := by dsimp [t0]; linarith
      have ht0nonneg : 0 ≤ t0 := by
        dsimp [t0, η]
        have := min_le_right (ε0 / 2) ((maximalTime g.1.toMetric).toReal / 2)
        linarith
      have hdist : dist t0 (maximalTime g.1.toMetric).toReal < ε0 := by
        rw [Real.dist_eq]
        have hηle : η ≤ ε0 / 2 := min_le_left _ _
        have habs : |t0 - (maximalTime g.1.toMetric).toReal| = η := by
          rw [show t0 - (maximalTime g.1.toMetric).toReal = -η by dsimp [t0]; ring,
            abs_neg, abs_of_pos hηpos]
        rw [habs]
        linarith
      have hθt0 : allHorizonTheta (maximalTime g.1.toMetric) - δ / 2 <
          allHorizonTheta (ENNReal.ofReal t0) := hball hdist
      let A : ℝ := 2 * (m : ℝ) / ((1 + t0) ^ 2 * δ) + 1
      have hAlarge : 2 * (m : ℝ) / ((1 + t0) ^ 2 * δ) < A := by dsimp [A]; linarith
      have hApos : 0 < A := by
        have hmnonneg : (0 : ℝ) ≤ (m : ℝ) := by positivity
        have hden : 0 < (1 + t0) ^ 2 * δ :=
          mul_pos (pow_pos (by linarith : (0 : ℝ) < 1 + t0) 2) hδpos
        have hnonneg : 0 ≤ 2 * (m : ℝ) / ((1 + t0) ^ 2 * δ) := div_nonneg (by positivity) hden.le
        linarith
      obtain ⟨t, htge, htlt, hKgt⟩ := curvatureMax_unbounded_on_terminal_slab (M := M) g.1
        hTfin ((maximalTime g.1.toMetric).toReal - t0) (by linarith) A
      have htge' : t0 ≤ t := by linarith
      have ht0' : 0 ≤ t := le_trans ht0nonneg htge'
      have htT : ENNReal.ofReal t < maximalTime g.1.toMetric :=
        (ENNReal.ofReal_lt_iff_lt_toReal ht0' (ne_of_lt hTfin)).mpr htlt
      have hKpos : 0 < curvatureMax g.1.toMetric t := lt_trans hApos hKgt
      have hextra : (m : ℝ) / ((1 + t) ^ 2 * curvatureMax g.1.toMetric t) < δ / 2 := by
        have hmnonneg : (0 : ℝ) ≤ (m : ℝ) := by positivity
        have hdenpos : 0 < (1 + t) ^ 2 * curvatureMax g.1.toMetric t :=
          mul_pos (pow_pos (by linarith : (0 : ℝ) < 1 + t) 2) hKpos
        have hden0pos : 0 < (1 + t0) ^ 2 * δ :=
          mul_pos (pow_pos (by linarith : (0 : ℝ) < 1 + t0) 2) hδpos
        have hKApos : 0 < (1 + t0) ^ 2 * A :=
          mul_pos (pow_pos (by linarith : (0 : ℝ) < 1 + t0) 2) hApos
        rcases eq_or_lt_of_le hmnonneg with hm0 | hmpos
        · rw [show (m : ℝ) = 0 by linarith]
          simp only [zero_div]
          linarith
        · have hdenle : (1 + t0) ^ 2 ≤ (1 + t) ^ 2 := by
            nlinarith [htge']
          have hstep1 : (m : ℝ) / ((1 + t) ^ 2 * curvatureMax g.1.toMetric t) ≤
              (m : ℝ) / ((1 + t0) ^ 2 * curvatureMax g.1.toMetric t) := by
            rw [div_le_div_iff₀ hdenpos
              (mul_pos (pow_pos (by linarith : (0 : ℝ) < 1 + t0) 2) hKpos)]
            have hdenle' : (1 + t0) ^ 2 * curvatureMax g.1.toMetric t ≤
                (1 + t) ^ 2 * curvatureMax g.1.toMetric t :=
              mul_le_mul_of_nonneg_right hdenle hKpos.le
            nlinarith [hmnonneg, hdenle']
          have hstep2 : (m : ℝ) / ((1 + t0) ^ 2 * curvatureMax g.1.toMetric t) <
              (m : ℝ) / ((1 + t0) ^ 2 * A) := by
            rw [div_lt_div_iff₀
              (mul_pos (pow_pos (by linarith : (0 : ℝ) < 1 + t0) 2) hKpos) hKApos]
            have hKA : (1 + t0) ^ 2 * A < (1 + t0) ^ 2 * curvatureMax g.1.toMetric t :=
              mul_lt_mul_of_pos_left hKgt (pow_pos (by linarith : (0 : ℝ) < 1 + t0) 2)
            nlinarith [hmpos, hKA]
          have hstep3 : (m : ℝ) / ((1 + t0) ^ 2 * A) < δ / 2 := by
            rw [div_lt_div_iff₀ hKApos (by norm_num : (0 : ℝ) < 2)]
            have hmul : 2 * (m : ℝ) < δ * ((1 + t0) ^ 2 * A) := by
              rw [div_lt_iff₀ hden0pos] at hAlarge
              nlinarith [hAlarge]
            nlinarith [hmul]
          linarith
      have hθgap : allHorizonTheta (ENNReal.ofReal t) +
          (m : ℝ) / ((1 + t) ^ 2 * curvatureMax g.1.toMetric t) <
            allHorizonTheta b := by
        have hθt : allHorizonTheta (ENNReal.ofReal t) ≤
            allHorizonTheta (maximalTime g.1.toMetric) :=
          allHorizonTheta_mono htT.le
        have : allHorizonTheta (maximalTime g.1.toMetric) + δ / 2 < allHorizonTheta b := by
          dsimp [δ]
          linarith
        linarith
      obtain ⟨W, hW, hgW, hWT, hKcont⟩ := hSmoothDep g.1 t ht0' htT
      have hKcontAt := hKcont t ht0' le_rfl
      have hval : Tendsto (fun n => (u n).1) atTop (𝓝 g.1) :=
        (continuous_subtype_val.tendsto g).comp hug
      have hreg : ∀ᶠ n in atTop, ENNReal.ofReal t < maximalTime (u n).1.toMetric :=
        hval.eventually ((isOpen_maximalTime_gt (M := M) hSmoothDep ht0').mem_nhds htT)
      have hKtend : Tendsto (fun n => curvatureMax (u n).1.toMetric t) atTop
          (𝓝 (curvatureMax g.1.toMetric t)) :=
        hKcontAt.tendsto.comp hval
      have hKev : ∀ᶠ n in atTop, curvatureMax g.1.toMetric t / 2 <
          curvatureMax (u n).1.toMetric t :=
        hKtend.eventually (Ioi_mem_nhds (by linarith : curvatureMax g.1.toMetric t / 2 <
          curvatureMax g.1.toMetric t))
      filter_upwards [hreg, hKev] with n hregn hKn
      have hKposn : 0 < curvatureMax (u n).1.toMetric t :=
        lt_trans (by linarith [hKpos]) hKn
      have hthetan := allHorizonTheta_sub_le_of_mem_sublevel (M := M) m (u n).1 (u n).2
        ht0' hregn hKposn
      have hKnle : (m : ℝ) / ((1 + t) ^ 2 * curvatureMax (u n).1.toMetric t) ≤
          2 * ((m : ℝ) / ((1 + t) ^ 2 * curvatureMax g.1.toMetric t)) := by
        have hmnonneg : (0 : ℝ) ≤ (m : ℝ) := by positivity
        have hdenpos : 0 < (1 + t) ^ 2 * curvatureMax (u n).1.toMetric t :=
          mul_pos (pow_pos (by linarith : (0 : ℝ) < 1 + t) 2) hKposn
        have hden0pos : 0 < (1 + t) ^ 2 * curvatureMax g.1.toMetric t :=
          mul_pos (pow_pos (by linarith : (0 : ℝ) < 1 + t) 2) hKpos
        rw [div_le_iff₀ hdenpos]
        have hden0 : (1 + t) ^ 2 * curvatureMax g.1.toMetric t <
            2 * ((1 + t) ^ 2 * curvatureMax (u n).1.toMetric t) := by
          nlinarith [hKn]
        have hratio : 1 ≤ (2 * ((1 + t) ^ 2 * curvatureMax (u n).1.toMetric t)) /
            ((1 + t) ^ 2 * curvatureMax g.1.toMetric t) := by
          rw [le_div_iff₀ hden0pos]
          linarith [hden0]
        calc
          (m : ℝ) = (m : ℝ) * 1 := by ring
          _ ≤ (m : ℝ) * ((2 * ((1 + t) ^ 2 * curvatureMax (u n).1.toMetric t)) /
                ((1 + t) ^ 2 * curvatureMax g.1.toMetric t)) :=
            mul_le_mul_of_nonneg_left hratio hmnonneg
          _ = 2 * ((m : ℝ) / ((1 + t) ^ 2 * curvatureMax g.1.toMetric t)) *
                ((1 + t) ^ 2 * curvatureMax (u n).1.toMetric t) := by
            field_simp
      have hθlt : allHorizonTheta (maximalTime (u n).1.toMetric) < allHorizonTheta b := by
        have : allHorizonTheta (maximalTime (u n).1.toMetric) ≤
            allHorizonTheta (ENNReal.ofReal t) +
              (m : ℝ) / ((1 + t) ^ 2 * curvatureMax (u n).1.toMetric t) := by
          linarith
        have h2 : (m : ℝ) / ((1 + t) ^ 2 * curvatureMax (u n).1.toMetric t) < δ := by
          have := hextra
          linarith
        have hθt : allHorizonTheta (ENNReal.ofReal t) ≤
            allHorizonTheta (maximalTime g.1.toMetric) :=
          allHorizonTheta_mono htT.le
        have hδeq : allHorizonTheta (maximalTime g.1.toMetric) + δ =
            allHorizonTheta b := by dsimp [δ]; ring
        linarith
      exact lt_of_not_ge fun hle => not_lt_of_ge (allHorizonTheta_mono hle) hθlt

end MaximalTimeContinuity


/-- Any function from a subsingleton topological space is continuous. -/
theorem continuous_of_subsingleton {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [Subsingleton α] (f : α → β) : Continuous f := by
  rw [continuous_def]
  intro s hs
  by_cases hα : Nonempty α
  · obtain ⟨a⟩ := hα
    by_cases ha : f a ∈ s
    · have hpre : f ⁻¹' s = Set.univ := by
        ext x
        simp [Subsingleton.elim x a, ha]
      rw [hpre]
      exact isOpen_univ
    · have hpre : f ⁻¹' s = ∅ := by
        ext x
        simp [Subsingleton.elim x a, ha]
      rw [hpre]
      exact isOpen_empty
  · have h : IsEmpty α := not_nonempty_iff.mp hα
    have hpre : f ⁻¹' s = ∅ := by
      ext x
      exact (h.false x).elim
    rw [hpre]
    exact isOpen_empty

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M] in
/-- On an empty manifold, each sublevel set is a subsingleton. -/
theorem subsingleton_allHorizonSublevel_of_isEmpty (hM : IsEmpty M) (m : ℕ) :
    Subsingleton (allHorizonSublevel M m) := by
  refine ⟨fun a b => Subtype.ext ?_⟩
  exact Met.ext_inner (fun x _ _ => (hM.false x).elim)

/-- Continuity of the maximal time on each sublevel set `D_m` in the relative topology
(`paper/generic-type-i.tex`, lines 562--575). -/
theorem continuous_maximalTime_sublevel (hSmoothDep : SmoothDependenceRegularSlab M) (m : ℕ) :
    Continuous (fun g : allHorizonSublevel M m => maximalTime g.1.toMetric) := by
  by_cases hne : Nonempty M
  · exact @continuous_maximalTime_sublevel_nonempty M _ _ _ _ _ _ hne hSmoothDep m
  · have hM : IsEmpty M := not_nonempty_iff.mp hne
    exact @continuous_of_subsingleton (allHorizonSublevel M m) ℝ≥0∞ _ _
      (subsingleton_allHorizonSublevel_of_isEmpty hM m) _


/-- The `all-horizon-category` statement of Section 3 (`paper/generic-type-i.tex`, lines
519--579), from Part 1, regular-time smooth dependence, and linear decay for immortal
solutions. -/
private theorem allHorizonCategory_of_hyp_aux
    (hCrit1 : ThmCriterionPart1Statement M)
    (hSmoothDep : SmoothDependenceRegularSlab M)
    (hImmortal : ImmortalLinearDecay M) :
    AllHorizonCategoryStatement M := by
  unfold AllHorizonCategoryStatement
  have hBcomp : {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M | HasBryantBlowUp g.toMetric} =
      (⋃ m : ℕ, allHorizonSublevel M m)ᶜ := by
    rw [← allHorizonFunctional_top_set_eq hCrit1 hImmortal]
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, allHorizonSublevel]
    constructor
    · intro hP h
      obtain ⟨m, hm⟩ := h
      have htop : (m : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
      rw [hP] at hm
      exact (not_le_of_gt htop) hm
    · intro h
      by_contra hne
      obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hne
      exact h ⟨m, le_of_lt hm⟩
  have hDclosed : ∀ m : ℕ, IsClosed (allHorizonSublevel M m) :=
    allHorizonSublevel_isClosed (M := M) hSmoothDep
  refine ⟨⟨allHorizonFunctional_lowerSemicontinuous (M := M) hSmoothDep,
    allHorizonSublevel_isClosed (M := M) hSmoothDep⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact allHorizonFunctional_eq_realSup (M := M)
  · exact ⟨allHorizonFunctional_top_set_eq hCrit1 hImmortal,
      isGδ_allHorizonFunctional_top (M := M) hSmoothDep⟩
  · refine ⟨?_, isOpen_allHorizonOpenDenseUnion (M := M), ?_⟩
    · rw [hBcomp]
      exact isMeagre_compl_iUnion_iff_nowhereDense (D := allHorizonSublevel M) hDclosed
    · rw [hBcomp]
      exact isMeagre_compl_iUnion_iff_dense (D := allHorizonSublevel M) hDclosed
  · exact fun m g hg t ht0 htT =>
      curvatureMax_le_of_mem_allHorizonSublevel (M := M) m g hg ht0 htT
  · exact continuous_maximalTime_sublevel (M := M) hSmoothDep

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M] in
/-- The `all-horizon-category` statement of Section 3 (`paper/generic-type-i.tex`, lines
519--579), from Part 1, regular-time smooth dependence, and linear decay for immortal
solutions. -/
theorem allHorizonCategory_of_hyp
    (hCrit1 : ThmCriterionPart1Statement M)
    (hSmoothDep : SmoothDependenceRegularSlab M)
    (hImmortal : ImmortalLinearDecay M) :
    AllHorizonCategoryStatement M := by
  have hOne : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  exact @allHorizonCategory_of_hyp_aux M _ _ _ _ _ hOne hCrit1 hSmoothDep hImmortal

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M] in
/-- `thm:main`'s equivalence between meagreness and nowhere denseness of Bryant blow-ups,
as a corollary of `all-horizon-category`. -/
private theorem thmMainEquivNowhereDense_of_hyp_aux
    (hCrit1 : ThmCriterionPart1Statement M)
    (hSmoothDep : SmoothDependenceRegularSlab M)
    (hImmortal : ImmortalLinearDecay M) :
    ThmMainEquivNowhereDenseStatement M := by
  unfold ThmMainEquivNowhereDenseStatement ThmMainBryantMeagreStatement
    ThmMainBryantNowhereDenseStatement
  obtain ⟨-, -, -, ⟨hND, -, -⟩, -, -⟩ :=
    allHorizonCategory_of_hyp (M := M) hCrit1 hSmoothDep hImmortal
  exact hND

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M] in
/-- `thm:main`'s equivalence between meagreness and nowhere denseness of Bryant blow-ups,
as a corollary of `all-horizon-category`. -/
theorem thmMainEquivNowhereDense_of_hyp
    (hCrit1 : ThmCriterionPart1Statement M)
    (hSmoothDep : SmoothDependenceRegularSlab M)
    (hImmortal : ImmortalLinearDecay M) :
    ThmMainEquivNowhereDenseStatement M := by
  exact @thmMainEquivNowhereDense_of_hyp_aux M _ _ _ _ _ hCrit1 hSmoothDep hImmortal

end ThetaAndRealSup

end GenericTypeI
