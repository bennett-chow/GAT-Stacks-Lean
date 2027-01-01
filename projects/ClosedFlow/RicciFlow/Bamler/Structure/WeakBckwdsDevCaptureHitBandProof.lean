/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabAssembly
import RicciFlow.Bamler.Structure.LimitRowConvergentPointFloorProof

/-! # The band child over the equicontinuity child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.5748 (`eq_def_q_i_codim_2`) and
l.7292–7294; Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence`
(Theorem 9.31).

`weakBckwdsDevCaptureHitBand_of_children` proves the frozen
`WeakBckwdsDevCaptureHitBandStatement` (`WeakBckwdsDevForwardSlabAssembly.lean`) over two
children; child (H) is proved here (`weakBckwdsDevHitRowBand`), so
`weakBckwdsDevCaptureHitBand_of_equicont` rests on child (E) alone.

* **(H) hit values, proved** `WeakBckwdsDevHitRowBandStatement`: on a compact set of the slice
  limit where `q₀ < q_L` and `f_L < G`, the row radial functions and potentials at the slices,
  read through the limit charts, lie eventually in the band `(q₀ + δ, G - δ)` for one `δ > 0`.
* **(E) equicontinuity along the glued maps, open** `WeakBckwdsDevAlongRadialEquicontStatement`:
  at a point `y₀ ∈ ℛ*` the row radial functions and potentials read along the glued maps of
  Theorem 9.31 are eventually `δ`-close to their values at `y₀` on a neighbourhood of `y₀` in
  `ℛ*`.

The assembly reads the band along the family `(Dg.map k y'', t(y''))` of Theorem 9.31(c)
(`point_tendsto`), restricted to the frequently many indices at which a captured hit lies in the
neighbourhood. The row values never leave the rows, so no limit function `q∞` is formed, no
`∂_𝔱`-invariance is used, and the times of the hits only enter through child (H).

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis is a binder of any statement
here; neither `ℛ = ℛ*`, `SurvivalFloorExit`, the static-limit child, an endpoint radius floor nor
worldline persistence is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (H): the row values at captured chart images** (Bamler III, l.5748, and the slice
convergence of `Thm_limit_from_almost_cone`). On a compact `K` of the slice limit with
`q₀ < q_L` and `f_L < G` there is `δ > 0` such that, eventually in `j`, at every `w ∈ K` the
row radial function and the row potential at the slice time, at the chart image of `w`, lie in
`[q₀ + δ, ∞)` and `(-∞, G - δ]`.

*Why true.* `q_L`, `f_L` are continuous, so on the compact `K` the strict bounds have a margin
`2δ`. On `K` (covered by finitely many compact chart pieces) `f_i ∘ chart → f_L` and
`y_i ∘ chart → y_L` uniformly (`potential_converges`, `coordinate_converges`), while
`Tᵢ - tᵢ → L.age` (`age_converges`) and `Wᵢ → W∞` (`entropy_converges`), so
`qᵢ ∘ chart → q_L` uniformly on `K`.

*Refute verdict.* Survives. Static flat rows with identity charts: `qᵢ = q_L = r²`. Without
compactness of `K` the margin can vanish. The row time `Tⱼ + (tⱼ - Tⱼ)` is the slice time. -/
def WeakBckwdsDevHitRowBandStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ K : Set L.Limit, IsCompact K →
  ∀ q₀ G : ℝ, (∀ w ∈ K, q₀ < L.radialPotential w ∧ L.potential w < G) →
  ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ w ∈ K,
    q₀ + δ ≤ (weakBckwdsDevSlabRows h L hξ hD j).radial (y (L.subsequence (ξ j)))
      ((weakBckwdsDevSlabRows h L hξ hD j).T +
        (t (L.subsequence (ξ j)) - (X (L.subsequence (ξ j))).time)) (L.chart (ξ j) w) ∧
    kernelPotential (weakBckwdsDevSlabRows h L hξ hD j).S.base.metric
      (weakBckwdsDevSlabRows h L hξ hD j).K
      ((weakBckwdsDevSlabRows h L hξ hD j).T +
        (t (L.subsequence (ξ j)) - (X (L.subsequence (ξ j))).time))
      (weakBckwdsDevSlabRows h L hξ hD j).T (weakBckwdsDevSlabRows h L hξ hD j).p
      (L.chart (ξ j) w) ≤ G - δ

variable (E) in
/-- **Child (E): equicontinuity of the row values along the glued maps** (Bamler II Theorem
9.31(a), (c); Bamler III l.5748). At `y₀ ∈ ℛ*` with `t(y₀) ∈ [-2, -1]` and for `δ > 0` there
is a neighbourhood `O` of `y₀` such that, eventually in `m`, at every `y₁ ∈ O ∩ ℛ*` the row
radial function and the row potential read along `Dg.map m` at the time `t(y₁)` are within `δ`
of their values at `y₀`.

*Why true.* Take a compact neighbourhood `Q ⊆ ℛ*` of `y₀` (`ℛ*` is open). On `Q` the glued maps
converge smoothly (`joint_metric`, `time_vector`), the curvature radius and the conjugate
density are bounded below (`radius_lower`, `density_lower`), and `vₘ ∘ Dg.map m → v∞` in `C^∞`
(`density_joint`), so `fₘ ∘ Dg.map m` converges uniformly on `Q` to the continuous `f∞`. The
splitting maps solve the heat equation and have `∫ |∇yₘ|² dν ≤ C`, so by the Poincaré
inequality and the slice convergence of their means they are bounded in `L²(dν)`; with the
density floor and the curvature bounds, local parabolic estimates bound their space-time
derivatives on `Dg.map m (Q)`, uniformly in `m`. Hence `qₘ ∘ Dg.map m` is equicontinuous on
`Q`.

*Refute verdict.* Survives. Static flat rows with identity maps: `q`, `f` are fixed smooth
functions. Only points of `ℛ*` are read, so junk values of `Dg.map` off `ℛ*` are excluded. -/
def WeakBckwdsDevAlongRadialEquicontStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C → ∀ M : ℕ,
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ (k + M))).shiftStart < -3) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible
        (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3)))
      (Dg : LimitRowSpacetimeMapsAlong'' (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn
        hcompat id),
    ∀ y₀ ∈ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat,
      (y₀.time : ℝ) ∈ Icc (-2 : ℝ) (-1) → ∀ δ : ℝ, 0 < δ →
      ∃ O ∈ 𝓝 y₀, ∀ᶠ m in atTop, ∀ y₁ ∈ O,
        y₁ ∈ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat →
        |(weakBckwdsDevSlabRows h L hξ hD (φ m)).radial (y (L.subsequence (ξ (φ m))))
            ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (y₁.time : ℝ)) (Dg.map m y₁) -
          (weakBckwdsDevSlabRows h L hξ hD (φ m)).radial (y (L.subsequence (ξ (φ m))))
            ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (y₀.time : ℝ)) (Dg.map m y₀)| < δ ∧
        |kernelPotential (weakBckwdsDevSlabRows h L hξ hD (φ m)).S.base.metric
            (weakBckwdsDevSlabRows h L hξ hD (φ m)).K
            ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (y₁.time : ℝ))
            (weakBckwdsDevSlabRows h L hξ hD (φ m)).T (weakBckwdsDevSlabRows h L hξ hD (φ m)).p
            (Dg.map m y₁) -
          kernelPotential (weakBckwdsDevSlabRows h L hξ hD (φ m)).S.base.metric
            (weakBckwdsDevSlabRows h L hξ hD (φ m)).K
            ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (y₀.time : ℝ))
            (weakBckwdsDevSlabRows h L hξ hD (φ m)).T (weakBckwdsDevSlabRows h L hξ hD (φ m)).p
            (Dg.map m y₀)| < δ

/-! ## Child (H), proved -/

/-- **Uniform convergence on compacta from chart convergence.** If `fᵢ ∘ c.symm → F ∘ c.symm`
in `C^∞` on compacta of `c.target` for every atlas chart `c`, then `fᵢ → F` uniformly on every
compact set. -/
theorem eventually_abs_sub_le_of_chartConvergence {m : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] (f : ℕ → N → ℝ) (F : N → ℝ)
    (hconv : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin m)) N,
      MapCInfConvergenceOnCompacts c.target (fun i z => f i (c.symm z)) (fun z => F (c.symm z)))
    {K : Set N} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ w ∈ K, |f i w - F w| ≤ η := by
  refine hK.induction_on (p := fun s => ∀ᶠ i in atTop, ∀ w ∈ s, |f i w - F w| ≤ η)
    (Eventually.of_forall fun _ w hw => absurd hw (notMem_empty w))
    (fun s t hst ht => ht.mono fun i hi w hw => hi w (hst hw))
    (fun s t hs ht => (hs.and ht).mono fun i hi w hw => hw.elim (hi.1 w) (hi.2 w)) ?_
  intro x _
  have hc : chartAt (EuclideanSpace ℝ (Fin m)) x ∈ atlas (EuclideanSpace ℝ (Fin m)) N :=
    chart_mem_atlas _ x
  have hz : chartAt (EuclideanSpace ℝ (Fin m)) x x ∈
      (chartAt (EuclideanSpace ℝ (Fin m)) x).target :=
    (chartAt (EuclideanSpace ℝ (Fin m)) x).map_source (mem_chart_source _ x)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (chartAt (EuclideanSpace ℝ (Fin m)) x).open_target
    _ hz
  have hcl : Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin m)) x x) (r / 2) ⊆
      (chartAt (EuclideanSpace ℝ (Fin m)) x).target :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  obtain ⟨k0, hk0⟩ := hconv _ hc _ (isCompact_closedBall _ _) hcl 0 η hη
  refine ⟨(chartAt (EuclideanSpace ℝ (Fin m)) x).source ∩
      chartAt (EuclideanSpace ℝ (Fin m)) x ⁻¹' Metric.ball (chartAt (EuclideanSpace ℝ (Fin m)) x x)
        (r / 2), mem_nhdsWithin_of_mem_nhds ?_, ?_⟩
  · exact ((chartAt (EuclideanSpace ℝ (Fin m)) x).isOpen_inter_preimage
      Metric.isOpen_ball).mem_nhds
      ⟨mem_chart_source _ x, Metric.mem_ball_self (half_pos hr)⟩
  · refine eventually_atTop.2 ⟨k0, fun i hi w hw => ?_⟩
    have h := hk0 i hi 0 le_rfl _ (Metric.ball_subset_closedBall hw.2)
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero,
      (chartAt (EuclideanSpace ℝ (Fin m)) x).left_inv hw.1, Real.norm_eq_abs] at h
    exact h

/-- **The radial expression is Lipschitz in its data.** -/
theorem weakBckwdsDevHitBand_radial_close {k : ℕ} {τ τ' f f' W W' B η : ℝ} {z z' : Fin k → ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hτ : |τ - τ'| ≤ η) (hf : |f - f'| ≤ η) (hW : |W - W'| ≤ η)
    (hz : ∀ a, |z a - z' a| ≤ η) (hBτ : |τ'| ≤ B) (hBf : |f' - W'| ≤ B)
    (hBz : ∀ a, |z' a| ≤ B) :
    |(4 * τ * (f - W) - ∑ a, z a ^ 2) - (4 * τ' * (f' - W') - ∑ a, z' a ^ 2)| ≤
      η * (12 * B + 8 + k * (2 * B + 1)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hBτ
  have hτ1 : |τ| ≤ B + 1 := by
    rw [abs_le] at hτ hBτ ⊢
    constructor <;> linarith [hτ.1, hτ.2, hBτ.1, hBτ.2]
  have hfw : |(f - W) - (f' - W')| ≤ 2 * η := by
    rw [abs_le] at hf hW ⊢
    constructor <;> linarith [hf.1, hf.2, hW.1, hW.2]
  have e1 : |4 * τ * (f - W) - 4 * τ' * (f' - W')| ≤ η * (12 * B + 8) := by
    have hsplit : 4 * τ * (f - W) - 4 * τ' * (f' - W') =
        4 * τ * ((f - W) - (f' - W')) + 4 * (τ - τ') * (f' - W') := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : 4 * |τ| * |(f - W) - (f' - W')| ≤ 4 * (B + 1) * (2 * η) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hτ1 (by norm_num)) hfw (abs_nonneg _)
        (by linarith)
    have h2 : 4 * |τ - τ'| * |f' - W'| ≤ 4 * η * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left hτ (by norm_num)) hBf (abs_nonneg _)
        (by linarith)
    linarith
  have e2 : |∑ a, z a ^ 2 - ∑ a, z' a ^ 2| ≤ k * (η * (2 * B + 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ a ∈ (Finset.univ : Finset (Fin k)),
        |z a ^ 2 - z' a ^ 2| ≤ η * (2 * B + 1) := by
      intro a _
      have hza := hz a
      have hzb := hBz a
      have hsum : |z a + z' a| ≤ 2 * B + 1 := by
        rw [abs_le] at hza hzb ⊢
        constructor <;> linarith [hza.1, hza.2, hzb.1, hzb.2]
      rw [sq_sub_sq, abs_mul]
      calc |z a + z' a| * |z a - z' a| ≤ (2 * B + 1) * η :=
            mul_le_mul hsum hza (abs_nonneg _) (by linarith)
        _ = η * (2 * B + 1) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_rfl
  have hsplit : (4 * τ * (f - W) - ∑ a, z a ^ 2) - (4 * τ' * (f' - W') - ∑ a, z' a ^ 2) =
      (4 * τ * (f - W) - 4 * τ' * (f' - W')) - (∑ a, z a ^ 2 - ∑ a, z' a ^ 2) := by ring
  rw [hsplit]
  have e3 : |(4 * τ * (f - W) - 4 * τ' * (f' - W')) - (∑ a, z a ^ 2 - ∑ a, z' a ^ 2)| ≤
      η * (12 * B + 8) + k * (η * (2 * B + 1)) := by
    rw [abs_le] at e1 e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  calc _ ≤ η * (12 * B + 8) + k * (η * (2 * B + 1)) := e3
    _ = η * (12 * B + 8 + k * (2 * B + 1)) := by ring

/-- **Child (H), proved**: the margin of the strict cone bounds on the compact `K`, and the
uniform convergence of the potentials, coordinates, ages and entropies on `K`
(`potential_converges`, `coordinate_converges`, `age_converges`, `entropy_converges`). -/
theorem weakBckwdsDevHitRowBand : WeakBckwdsDevHitRowBandStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t L ξ hξ K hK q₀ G hqG hD
  -- the margin
  obtain ⟨δ₀, hδ₀, hmar⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ w ∈ K,
      q₀ + δ₀ ≤ L.radialPotential w ∧ L.potential w ≤ G - δ₀ := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun w hw => by rw [he] at hw; exact absurd hw (notMem_empty w)⟩
    have hcont : ContinuousOn (fun w => min (L.radialPotential w - q₀) (G - L.potential w)) K :=
      ((L.radialPotential_contMDiff.continuous.sub continuous_const).min
        (continuous_const.sub L.potential_smooth.continuous)).continuousOn
    obtain ⟨w₀, hw₀, hmin⟩ := hK.exists_isMinOn hne hcont
    refine ⟨min (L.radialPotential w₀ - q₀) (G - L.potential w₀),
      lt_min (sub_pos.2 (hqG w₀ hw₀).1) (sub_pos.2 (hqG w₀ hw₀).2), fun w hw => ?_⟩
    have h0 : min (L.radialPotential w₀ - q₀) (G - L.potential w₀) ≤
        min (L.radialPotential w - q₀) (G - L.potential w) := hmin hw
    have h1 := le_min_iff.1 h0
    constructor <;> linarith [h1.1, h1.2]
  -- the bounds on `K`
  have hcf : ContinuousOn (fun w => L.potential w - L.entropy) K :=
    (L.potential_smooth.continuous.sub continuous_const).continuousOn
  have hcy : ContinuousOn (fun w => fun a => L.coordinate a w) K :=
    (continuous_pi fun a => (L.coordinate_smooth a).continuous).continuousOn
  obtain ⟨Cf, hCf⟩ := hK.exists_bound_of_continuousOn hcf
  obtain ⟨Cy, hCy⟩ := hK.exists_bound_of_continuousOn hcy
  set B : ℝ := |L.age| + |Cf| + |Cy| with hB
  have hBτ : |L.age| ≤ B := by
    rw [hB]
    linarith [abs_nonneg Cf, abs_nonneg Cy]
  have hBf : ∀ w ∈ K, |L.potential w - L.entropy| ≤ B := by
    intro w hw
    have : ‖L.potential w - L.entropy‖ ≤ Cf := hCf w hw
    rw [Real.norm_eq_abs] at this
    rw [hB]
    linarith [le_abs_self Cf, abs_nonneg Cy, abs_nonneg L.age]
  have hBz : ∀ w ∈ K, ∀ a, |L.coordinate a w| ≤ B := by
    intro w hw a
    have h1 : ‖fun a => L.coordinate a w‖ ≤ Cy := hCy w hw
    have h2 : ‖L.coordinate a w‖ ≤ ‖fun a => L.coordinate a w‖ :=
      norm_le_pi_norm (fun a => L.coordinate a w) a
    rw [Real.norm_eq_abs] at h2
    rw [hB]
    linarith [le_abs_self Cy, abs_nonneg Cf, abs_nonneg L.age]
  -- the tolerance
  set Cc : ℝ := 12 * B + 8 + ((n - 2 : ℕ) : ℝ) * (2 * B + 1) with hCc
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hBτ
  have hCc1 : 1 ≤ Cc := by
    rw [hCc]
    have : (0 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) * (2 * B + 1) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  set η : ℝ := min 1 (δ₀ / (2 * Cc)) with hη
  have hη0 : 0 < η := lt_min one_pos (div_pos hδ₀ (by linarith))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηC : η * Cc ≤ δ₀ / 2 := by
    calc η * Cc ≤ δ₀ / (2 * Cc) * Cc :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      _ = δ₀ / 2 := by field_simp
  have hηδ : η ≤ δ₀ / 2 := by nlinarith
  -- the uniform convergences, along the `L`-index
  have hfu := eventually_abs_sub_le_of_chartConvergence
    (fun i w => kernelPotential (X (L.subsequence i)).data.S.base.metric
      (X (L.subsequence i)).kernel (t (L.subsequence i)) (X (L.subsequence i)).time
      (X (L.subsequence i)).data.basepoint (L.chart i w)) L.potential
    (fun c hc => L.potential_converges c hc) hK hη0
  have hyu : ∀ᶠ i in atTop, ∀ a : Fin (n - 2), ∀ w ∈ K,
      |y (L.subsequence i) a (t (L.subsequence i)) (L.chart i w) - L.coordinate a w| ≤ η :=
    eventually_all.2 fun a => eventually_abs_sub_le_of_chartConvergence
      (fun i w => y (L.subsequence i) a (t (L.subsequence i)) (L.chart i w)) (L.coordinate a)
      (fun c hc => L.coordinate_converges a c hc) hK hη0
  have hτu : ∀ᶠ i in atTop,
      |((X (L.subsequence i)).time - t (L.subsequence i)) - L.age| ≤ η := by
    filter_upwards [L.age_converges.eventually (Metric.closedBall_mem_nhds _ hη0)] with i hi
    rw [Real.dist_eq] at hi
    exact hi
  have hWu : ∀ᶠ i in atTop, |(X (L.subsequence i)).entropy - L.entropy| ≤ η := by
    filter_upwards [L.entropy_converges.eventually (Metric.closedBall_mem_nhds _ hη0)] with i hi
    rw [Real.dist_eq] at hi
    exact hi
  refine ⟨δ₀ / 2, half_pos hδ₀, ?_⟩
  filter_upwards [hξ.tendsto_atTop.eventually (((hfu.and hyu).and hτu).and hWu)] with j hj w hw
  obtain ⟨⟨⟨hfj, hyj⟩, hτj⟩, hWj⟩ := hj
  have hfw := hfj w hw
  have hT : (weakBckwdsDevSlabRows h L hξ hD j).T +
      (t (L.subsequence (ξ j)) - (X (L.subsequence (ξ j))).time) = t (L.subsequence (ξ j)) := by
    change (X (L.subsequence (ξ j))).time +
      (t (L.subsequence (ξ j)) - (X (L.subsequence (ξ j))).time) = t (L.subsequence (ξ j))
    ring
  have hq := weakBckwdsDevHitBand_radial_close hη0.le hη1 hτj hfw hWj (fun a => hyj a w hw)
    hBτ (hBf w hw) (fun a => hBz w hw a)
  have hqe : (weakBckwdsDevSlabRows h L hξ hD j).radial (y (L.subsequence (ξ j)))
      ((weakBckwdsDevSlabRows h L hξ hD j).T +
        (t (L.subsequence (ξ j)) - (X (L.subsequence (ξ j))).time)) (L.chart (ξ j) w) =
      4 * ((X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j))) *
        (kernelPotential (X (L.subsequence (ξ j))).data.S.base.metric
          (X (L.subsequence (ξ j))).kernel (t (L.subsequence (ξ j)))
          (X (L.subsequence (ξ j))).time (X (L.subsequence (ξ j))).data.basepoint
          (L.chart (ξ j) w) - (X (L.subsequence (ξ j))).entropy) -
        ∑ a, y (L.subsequence (ξ j)) a (t (L.subsequence (ξ j))) (L.chart (ξ j) w) ^ 2 := by
    unfold LimitRow.radial
    rw [hT]
    rfl
  have hfe : kernelPotential (weakBckwdsDevSlabRows h L hξ hD j).S.base.metric
      (weakBckwdsDevSlabRows h L hξ hD j).K
      ((weakBckwdsDevSlabRows h L hξ hD j).T +
        (t (L.subsequence (ξ j)) - (X (L.subsequence (ξ j))).time))
      (weakBckwdsDevSlabRows h L hξ hD j).T (weakBckwdsDevSlabRows h L hξ hD j).p
      (L.chart (ξ j) w) =
      kernelPotential (X (L.subsequence (ξ j))).data.S.base.metric
        (X (L.subsequence (ξ j))).kernel (t (L.subsequence (ξ j)))
        (X (L.subsequence (ξ j))).time (X (L.subsequence (ξ j))).data.basepoint
        (L.chart (ξ j) w) := by
    rw [hT]
    rfl
  have hqL : L.radialPotential w =
      4 * L.age * (L.potential w - L.entropy) - ∑ a, L.coordinate a w ^ 2 := rfl
  rw [hqe, hfe]
  rw [← hqL] at hq
  have hm := hmar w hw
  rw [abs_le] at hq hfw
  constructor <;> nlinarith [hq.1, hq.2, hfw.1, hfw.2, hm.1, hm.2, hηC, hηδ]

/-! ## The assembly -/

/-- The lower band transfer: `a > b - δ/2 > c - δ ≥ q₀`. -/
theorem weakBckwdsDevHitBand_lower_aux {q₀ δ a b c : ℝ} (h1 : -(δ / 2) < a - b) (h2 : c - b < δ / 2)
    (h3 : q₀ + δ ≤ c) : q₀ ≤ a := by
  linarith

/-- The upper band transfer: `a < b + δ/2 < c + δ ≤ G`. -/
theorem weakBckwdsDevHitBand_upper_aux {G δ a b c : ℝ} (h1 : a - b < δ / 2) (h2 : -(δ / 2) < c - b)
    (h3 : c ≤ G - δ) : a ≤ G := by
  linarith

/-- **The band child over (H) and (E).** Take `δ` from (H) on `closure V` and the neighbourhood
`O` of (E) for `δ / 2`. At `y'' ∈ O ∩ ℛ*` with `t(y'') ∈ [-2, -1]`, pass to the frequently many
indices `k` at which a captured hit `y_h ∈ O ∩ ℛ*` exists and (E), (H) hold at the row `φ (κ k)`;
there `qₘ(Dg.map m y'') > qₘ(Dg.map m y_h) - δ ≥ q₀` and `fₘ(Dg.map m y'') < G`, and the family
`(Dg.map m y'', t(y''))` converges to `y''` within `C` (`point_tendsto`). -/
theorem weakBckwdsDevCaptureHitBand_of_children
    (hH : WeakBckwdsDevHitRowBandStatement.{u} E)
    (hE : WeakBckwdsDevAlongRadialEquicontStatement.{u} E) :
    WeakBckwdsDevCaptureHitBandStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t ht L ξ hξ θ₀ V hVc hsub q₀ G hqG hD φ R C hlim M hlt hS
    hI hIn hcompat Dg κ hκ y₀ hy₀ hy₀t hacc
  obtain ⟨δ, hδ, hHev⟩ := hH n hdim h2n Y X D ε y U ψ h t L ξ hξ (closure V) hVc q₀ G hqG hD
  obtain ⟨O, hO, hOev⟩ := hE n hdim h2n Y X D ε y U ψ h t ht L ξ hξ hD φ R C hlim M hlt hS hI
    hIn hcompat Dg y₀ hy₀ hy₀t (δ / 2) (half_pos hδ)
  refine ⟨O, hO, fun y'' hy''O hy''S hy''t => ?_⟩
  have hφ : StrictMono φ := hlim.1
  have hfreq := (hacc O hO).and_eventually
    ((hκ.tendsto_atTop.eventually hOev).and ((hφ.comp hκ).tendsto_atTop.eventually hHev))
  obtain ⟨σ, hσ, hgood⟩ := extraction_of_frequently_atTop hfreq
  have hκσ : StrictMono (fun l => κ (σ l)) := hκ.comp hσ
  set s' : ℕ → ℝ := fun k =>
    max (weakBckwdsDevSlabRows h L hξ hD (φ k)).shiftStart (y''.time : ℝ) with hs'
  have hs'mem : ∀ k, s' k ∈ Ico (weakBckwdsDevSlabRows h L hξ hD (φ k)).shiftStart 0 :=
    fun k => ⟨le_max_left _ _, max_lt (weakBckwdsDevSlabRows h L hξ hD (φ k)).shiftStart_lt
      (by linarith [hy''t.2])⟩
  have hs'eq : ∀ k, M ≤ k → s' k = (y''.time : ℝ) := by
    intro k hk
    have h3 := hlt (k - M)
    rw [Nat.sub_add_cancel hk] at h3
    exact max_eq_right (by linarith [hy''t.1])
  have hs'lim : Tendsto s' atTop (𝓝 (y''.time : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop M] with k hk
    exact (hs'eq k hk).symm
  have hpt := (Dg.point_tendsto y'' hy''S s' hs'lim hs'mem).comp' hκσ
  refine ⟨fun l => κ (σ l), fun l => s' (κ (σ l)), fun l => Dg.map (κ (σ l)) y'', hκσ, hpt, ?_⟩
  filter_upwards [eventually_ge_atTop M] with l hl
  have hMl : M ≤ κ (σ l) := hl.trans (hκσ.id_le l)
  obtain ⟨⟨yh, hyhO, hyhS, w, hw, hyht, hmap⟩, hEq, hHj⟩ := hgood l
  dsimp only [Function.comp_apply] at hEq hHj
  obtain ⟨e1q, e1f⟩ := hEq y'' hy''O hy''S
  obtain ⟨e2q, e2f⟩ := hEq yh hyhO hyhS
  obtain ⟨hq, hf⟩ := hHj w hw
  rw [← hmap, ← hyht] at hq hf
  rw [hs'eq _ hMl]
  rw [abs_lt] at e1q e1f e2q e2f
  exact ⟨weakBckwdsDevHitBand_lower_aux e1q.1 e2q.2 hq,
    weakBckwdsDevHitBand_upper_aux e1f.2 e2f.1 hf⟩

/-- **The band child over child (E) alone**, child (H) being proved. -/
theorem weakBckwdsDevCaptureHitBand_of_equicont
    (hE : WeakBckwdsDevAlongRadialEquicontStatement.{u} E) :
    WeakBckwdsDevCaptureHitBandStatement.{u} E :=
  weakBckwdsDevCaptureHitBand_of_children weakBckwdsDevHitRowBand hE

end RicciFlow.Bamler.Structure
