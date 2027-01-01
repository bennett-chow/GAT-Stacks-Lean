/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartVolume

/-! # The Hessian identity `∇²y∞ = 0` in the limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem
`Thm_limit_from_strong_splitting` (line 5331), identity `∇²y∞_j = 0` of
`eq_y_infty_identities`.

We prove `StrongSplittingSliceHessianStatement` (the frozen child of
`RicciFlow.Bamler.Structure.LimitFromStrongSplitting`) over two named children and the
proved volume theorem `sliceChartVolumeLower`:

* `SliceHessianChartConvergenceStatement E k` (local differential geometry): the squared
  row Hessian norms, read through the slice charts, converge locally uniformly to the
  squared Hessian norm of the limit. This is the `C²` convergence of the coordinates and
  the `C¹` convergence of the pulled back metrics in a chart.
* `SliceRowHessianSmallStatement E k` (local parabolic estimates): at the single time
  `T + t`, the conjugate `L²` norm of the row Hessian over the chart image of a compact
  set tends to zero. Prop 12.21 (`Prop_properties_splitting_map`, the weighted Hessian
  bound, `IsStrongSplittingMap.quantitative_properties`) only bounds a space-time
  integral; the single-time local bound needs the two-sided curvature-radius floor and
  the density floor on the time window `[T + t - η, T + t + η]` of `SliceConvergence`.

The glue (`strongSplittingSliceHessian_of_children`): if `D = |∇²y∞_a|²(z₀) > 0`, the
row value is `≥ D / 2` on the chart image of a neighbourhood of `z₀`; the density floor
at `σ = 0` and the volume theorem give conjugate mass `≥ c m` there, so the local
conjugate `L²` norm of the row Hessian is `≥ D c m / 2`, against the second child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open Bamler
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- The squared row Hessian norm `|∇²yᵢ_a|²` at time `T + t`. -/
def rowHessNormSq [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : LimitRow.{u} E Y) {k : ℕ}
    (y : Fin k → ℝ → Z.M → ℝ) (t : ℝ) (a : Fin k) (x : Z.M) : ℝ :=
  normSq0S (Z.S.base.metric (Z.T + t)) x 2
    (hessTensorAt (Z.S.base.metric (Z.T + t)) (y a (Z.T + t)) x)

/-! ## Children -/

variable (E) in
/-- **Child (Hessian convergence through the charts).** Bamler III
(arXiv:2009.03243v2), proof of `Thm_limit_from_strong_splitting`, around line 5331 of
`RF-30-arxiv-2.tex`: the coordinates converge in `C^∞_loc`. In a chart `c` at `z₀`,
eventually `chart ∘ c.symm` is a local diffeomorphism (its pulled back metric converges
to a positive definite one and `d = dim E`); the row Hessian at `chart (c.symm w)` is
computed from the second derivatives of `yᵢ ∘ chart ∘ c.symm` and the first derivatives
of the pulled back metric, which converge uniformly near `c z₀`; the squared Hessian
norm of the limit is continuous. -/
def SliceHessianChartConvergenceStatement [NeZero (Module.finrank ℝ E)] (k : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t : ℝ, t < 0 →
    ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (N : Type u)
      [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
      [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
      (g : SmoothRiemannianMetric (𝓡 d) N), d = Module.finrank ℝ E →
    ∀ L : SliceConvergence X φ t g, ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ yinf : Fin k → N → ℝ,
      L.CoordinateLimit y ψ yinf →
      ∀ a z₀, ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 z₀, ∀ᶠ i in atTop, ∀ z ∈ V,
        |rowHessNormSq (X (φ (ψ i))) (y (φ (ψ i))) t a (L.chart (ψ i) z) -
          normSq0S g z₀ 2 (hessTensorAt g (yinf a) z₀)| ≤ ε

variable (E) in
/-- **Child (single-time local Hessian smallness).** Bamler III (arXiv:2009.03243v2),
proof of `Thm_limit_from_strong_splitting` ("standard local derivative estimates and
`Prop_properties_splitting_map`"): for a compact `K ⊆ N`, the conjugate `L²` norm at
time `T + t` of the row Hessian over the chart image of `K` tends to zero. Proof: the
weighted Hessian bound of 12.21 (`p = q = 0`, `α = 0`) gives `∫∫ |∇²yᵢ|² dν ds → 0`
over the band; the density floor on `[T + t - η, T + t + η]` turns it into a local
space-time `L²` bound for the Riemannian measure; under Ricci flow
`□ |∇²u|² ≤ C |Rm| |∇²u|²` for heat solutions, and the two-sided curvature-radius floor
gives a parabolic mean value inequality, so `|∇²yᵢ| → 0` uniformly on the chart image of
`K` at time `T + t`; the conjugate measure is a probability measure. -/
def SliceRowHessianSmallStatement [NeZero (Module.finrank ℝ E)] (k : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t : ℝ, t < 0 →
    ∀ (d : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
      [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
      (g : SmoothRiemannianMetric (𝓡 d) N), d = Module.finrank ℝ E →
    ∀ L : SliceConvergence X φ t g, ∀ a, ∀ K : Set N, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop,
        ∫⁻ x in L.chart i '' K, ENNReal.ofReal (rowHessNormSq (X (φ i)) (y (φ i)) t a x)
          ∂conjugateKernelMeasure (X (φ i)).S.base.metric (X (φ i)).K (X (φ i)).T
            (X (φ i)).p ((X (φ i)).T + t) ≤ ENNReal.ofReal ε

/-! ## The glue -/

/-- **`∇²y∞ = 0`, over the two children and the proved volume theorem.** -/
theorem strongSplittingSliceHessian_of_children [NeZero (Module.finrank ℝ E)] {k : ℕ}
    (hC : SliceHessianChartConvergenceStatement.{u} E k)
    (hS : SliceRowHessianSmallStatement.{u} E k) :
    StrongSplittingSliceHessianStatement.{u} E k := by
  intro Y X y hlim hy φ hφ t ht d _ N _ _ _ _ _ g hd L ψ hψ yinf hyinf a z₀
  by_contra hne
  set D : ℝ := normSq0S g z₀ 2 (hessTensorAt g (yinf a) z₀) with hD
  have hD0 : 0 < D :=
    lt_of_le_of_ne (normSq0S_nonneg _ _ _ _)
      (Ne.symm fun h => hne ((normSq0S_eq_zero_iff _ _ _ _).mp h))
  obtain ⟨V, hVmem, hev1⟩ := hC Y X y hlim hy φ hφ t ht d N g hd L ψ hψ yinf hyinf a z₀
    (D / 2) (by positivity)
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) N
  obtain ⟨K₀, hK₀, hK₀mem⟩ := exists_compact_mem_nhds z₀
  obtain ⟨η, hη, c, hc, hev2⟩ := L.density_lower K₀ hK₀
  obtain ⟨m, hm, hev3⟩ :=
    sliceChartVolumeLower Y X φ t d N g hd L z₀ (V ∩ K₀) (inter_mem hVmem hK₀mem)
  have hψt := hψ.tendsto_atTop
  have hev4 := hS Y X y hlim hy φ hφ t ht d N g hd L a K₀ hK₀
    (D / 2 * (c * m) / 2) (by positivity)
  obtain ⟨i, hi1, hi2, hi3, hi4⟩ :=
    (hev1.and ((hψt.eventually hev2).and ((hψt.eventually hev3).and
      (hψt.eventually hev4)))).exists
  set Z := X (φ (ψ i)) with hZ
  obtain ⟨A, hAm, hAV, hAvol⟩ := hi3
  set ν := conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p (Z.T + t) with hν
  set f : Z.M → ℝ := fun x => rowHessNormSq Z (y (φ (ψ i))) t a x with hf
  -- pointwise lower bounds on `A`
  have hA (x : Z.M) (hx : x ∈ A) :
      D / 2 ≤ f x ∧ c ≤ Z.K Z.p Z.T x (Z.T + t) := by
    obtain ⟨z, ⟨hzV, hzK⟩, rfl⟩ := hAV hx
    refine ⟨?_, ?_⟩
    · have h1 := hi1 z hzV
      have h2 := (abs_le.mp h1).1
      simp only [hf]
      linarith
    · have := hi2 0 ⟨by linarith, hη.le⟩ z hzK
      simpa using this
  -- the conjugate mass of `A`
  have hνA : ENNReal.ofReal c * ENNReal.ofReal m ≤ ν A := by
    rw [hν, conjugateKernelMeasure_of_lt _ _ (by linarith) _, withDensity_apply _ hAm]
    calc ENNReal.ofReal c * ENNReal.ofReal m
        ≤ ENNReal.ofReal c * sliceVolume Z.S.base.metric (Z.T + t) A := by gcongr
      _ = ∫⁻ _ in A, ENNReal.ofReal c ∂sliceVolume Z.S.base.metric (Z.T + t) := by
          rw [setLIntegral_const]
      _ ≤ _ := setLIntegral_mono' hAm fun x hx => ENNReal.ofReal_le_ofReal (hA x hx).2
  have hAK : A ⊆ L.chart (ψ i) '' K₀ :=
    hAV.trans (image_mono inter_subset_right)
  -- the local integral, bounded below and above
  have hlow : ENNReal.ofReal (D / 2 * (c * m)) ≤ ENNReal.ofReal (D / 2 * (c * m) / 2) := by
    calc ENNReal.ofReal (D / 2 * (c * m))
        = ENNReal.ofReal (D / 2) * (ENNReal.ofReal c * ENNReal.ofReal m) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hc.le]
      _ ≤ ENNReal.ofReal (D / 2) * ν A := by gcongr
      _ = ∫⁻ _ in A, ENNReal.ofReal (D / 2) ∂ν := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in A, ENNReal.ofReal (f x) ∂ν :=
          setLIntegral_mono' hAm fun x hx => ENNReal.ofReal_le_ofReal (hA x hx).1
      _ ≤ ∫⁻ x in L.chart (ψ i) '' K₀, ENNReal.ofReal (f x) ∂ν := lintegral_mono_set hAK
      _ ≤ ENNReal.ofReal (D / 2 * (c * m) / 2) := hi4
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlow
  have hpos : 0 < D / 2 * (c * m) := by positivity
  linarith

end RicciFlow.Bamler.Structure
