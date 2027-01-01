/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeChartError
import OriginalBandLawSources

/-! # The marked heat limit from graph and local scalar data -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (W : TopologicalSpace.Opens M) : MeasurableSpace W := borel W
private local instance (W : TopologicalSpace.Opens M) : BorelSpace W := ⟨rfl⟩
open UniformSpace
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- Chart, concentration and transfer inputs on a given fiber. All
radii use the same scalar observable. The local squared errors use
the background volume and the comparison uses a measure on F. -/
def nativeFiberAverages {G R : Type*} [MeasurableSpace G] [MetricSpace R]
    [MeasurableSpace R] [BorelSpace R] (j : G → R) (ρ : Measure G) (d : G → ℝ)
    (F : Set R) : Prop :=
  ∃ (N : Set R) (W : ℝ → R → ℝ) (ν : Measure F) (b C : ℝ) (e h : ℝ → ℝ),
    MeasurableSet N ∧ (∀ p ∈ F, N ∈ 𝓝 p) ∧ IsFiniteMeasure ν ∧ 0 < b ∧ 0 < C ∧
    Tendsto e (𝓝[>] 0) (𝓝 0) ∧ Tendsto h (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Measurable (W r) ∧ ContinuousOn (W r) F ∧
      (∀ x ∈ N, ∀ p ∈ F, dist x p ≤ r → |W r x - W r p| ≤ C / r * dist x p) ∧
      (∀ a : F, ∃ μ σ : Measure F, IsFiniteMeasure μ ∧ σ ≤ ν ∧
        b ≤ μ.real (Metric.ball a (r ^ 2)) ∧
        ∀ (ψ : ℝ → ℝ) (D : ℝ), ContDiff ℝ ∞ ψ → 0 ≤ D →
          (∀ t, ψ t ∈ Icc (0 : ℝ) 1) → (∀ t, |deriv ψ t| ≤ D) →
          (∫ x : F, ψ (W r x) ∂μ) ≤ (∫ x : F, ψ (W r x) ∂σ) + D * h r) ∧
      ∃ (n : ℕ) (w : Fin n → R → ℝ) (U : Fin n → ℝ → R → ℝ),
        (∀ x ∈ N, (∀ i, 0 ≤ w i x) ∧ (∑ i, w i x) = 1 ∧
          ∀ v ≤ Real.log (Real.sqrt r), W (Real.exp v) x = ∑ i, w i x * U i v x) ∧
        (∀ i, IntegrableOn (fun x => w i (j x) * (d x - U i (Real.log r) (j x)) ^ 2)
          (j ⁻¹' N) ρ) ∧
        (∑ i, ∫ x in j ⁻¹' N, w i (j x) * (d x - U i (Real.log r) (j x)) ^ 2 ∂ρ) ≤
          C * r ^ 2 ∧
        ∀ x ∈ N, ∀ p ∈ F, dist x p ≤ r → ∀ i, ∃ (V da db ddb : ℝ → ℝ) (B : ℝ),
          V (Real.log (Real.sqrt r)) - V (Real.log r) ≤ e r ∧
          ∀ v ≤ Real.log (Real.sqrt r), HasDerivAt (fun t => U i t x) (da v) v ∧
            HasDerivAt V (db v) v ∧ HasDerivAt db (ddb v) v ∧
            V v ≤ B ∧ da v ^ 2 ≤ C * ddb v

/-- Keep the same analytic assumptions and the same limit, replacing
the sampling hypothesis by the separate geometric inputs. -/
def nativeGraphMarkedHeatContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (α a T B q C : ℝ) (W : TopologicalSpace.Opens M)
      (h : SmoothRiemannianMetric II W) (φ v : ℝ → C^∞⟮II, M; ℝ⟯) (ψ : M → ℝ),
    let μ := fun r => riemannianVolumeMeasure II M (S.family.metric r)
    α < a → a < T → 0 ≤ B → nativeAffinePotentialPath S α T φ v →
    (∀ t ∈ Ioo α T, ∀ x, -B ≤ S.scalar t x) →
    (∀ s b : ℝ, α < s → s < b → b < T →
      slabLogLaplacian S s (b - s) ∧
      (∃ L : C^∞⟮II, M; ℝ⟯, exceptionalSlabBounds S s (b - s) L) ∧
      ∃ (W : TopologicalSpace.Opens M) (L : M → ℝ) (A V : ℝ),
        nativeProperLog (E := E) W L ∧ 0 ≤ A ∧
        (∀ t ∈ Icc s b, IsFiniteMeasure (μ t) ∧ (μ t).real univ ≤ V ∧
          ∀ x ∈ (W : Set M),
            laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) L x ≤ A) ∧
        (∀ᵐ r ∂volume.restrict (Ioo 0 (b - s)),
          (∀ x ∈ (W : Set M), ∀ Y, 0 ≤ hermitianHessian (S.family.metric (s + r)) L x Y Y) ∧
          (∀ᵐ x ∂μ (s + r), x ∈ (W : Set M)))) →
    1 < q → 0 < C → (∀ᵐ y ∂μ a, y ∈ (W : Set M)) →
    (∀ t ∈ Ioo a T, nativeSupportAll (S.family.metric t) (1 - 1 / q) C) →
    nativeUniformOpenLog S a T W → CanonicalKahler.Hermitian h → nativeTerminalMetricLimit S T W h →
    (∀ x ∈ (W : Set M), Tendsto (fun b => φ b x) (𝓝[<] T) (𝓝 (ψ x))) →
    ∀ [PreconnectedSpace W],
    let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional II
    let : PseudoMetricSpace W := h.toPseudoMetricSpace
    let X := Completion W
    let ι : W → X := fun x => x
    let G := Set.range ι
    ∀ {R Y : Type*} [MetricSpace R] [CompactSpace R] [MeasurableSpace R] [BorelSpace R]
        [MetricSpace Y] [CompleteSpace Y] (j₀ : M → R) (f : R → Y) (L : ℝ≥0)
        (η : Measure R) [IsFiniteMeasure η] (p q' : ℝ) (H : R → ℝ),
      let i := fun x : W => j₀ x
      let ρ := η.comap i
      MeasurableEmbedding j₀ → p.HolderConjugate q' → (∀ x, 0 ≤ H x) →
      MemLp H (ENNReal.ofReal p) η →
      Measure.map j₀ (μ a) = η.withDensity (fun x => ENNReal.ofReal (H x)) →
      Continuous f → LipschitzWith L (f ∘ i) → DenseRange (f ∘ i) →
      (∀ y, nativeMarkedGraphCharts f y) → (∀ y, IsPreconnected {b | f b = y}) →
      (∀ mark : X → Y, LipschitzWith L mark → (∀ x : W, mark (ι x) = f (i x)) →
        ∀ z : X, nativeFiberAverages i ρ (fun x => dist z (ι x)) {b | f b = mark z}) →
      ∃ hc : CompactSpace X, let : CompactSpace X := hc
      ∃ j : G → M, (∀ x : W, j ⟨ι x, x, rfl⟩ = x.val) ∧
      ∃ K₀ : ℝ, 0 < K₀ ∧
      let K := fun r => K₀ / (T - r) ^ (q / (q - 1))
      ∃ (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (F : ℝ → G → (M →ᵇ ℝ) → ℝ)
          (k : ∀ r, X → Lp ℝ 2 (μ r)),
        (∀ s ∈ Ico a T, nativeRegularClock S G j s T (k s) ∧
          CanonicalKahlerPotential.IsKahler (S.family.metric s) ∧
          nativeHeatRowFamily (μ s) (Subtype.val : G → X) (K s) (T - s) (F s) (k s) ∧
          (∀ y f, Tendsto (fun t => P s t f (j y)) (𝓝[<] T) (𝓝 (F s y f))) ∧
          ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) ∧
        (∀ z, let ν := fun r => nativeRowMeasure (μ r) (k r z)
          nativeFixedPoleHeat a T ν P ∧
            ∀ r ∈ Ico a T, ν r ≪ μ r ∧ ν r ≤ ENNReal.ofReal (K r) • μ r ∧
              ∀ f : M → ℝ, Integrable f (μ r) →
                Integrable f (ν r) ∧ (∫ x, f x ∂ν r) = nativeRowEval (μ r) (k r) f z) ∧
        let V := fun s => {g : X → ℝ | ∃ u : M →ᵇ ℝ,
          (∀ x y, edist (u x) (u y) ≤ riemannianEDistOf (S.family.metric s) x y) ∧
          (fun z => ∫ x, u x ∂nativeRowMeasure (μ s) (k s z)) = g}
        TendstoUniformly (fun t (w : X × X) => nativeHeatGap (V t) w.1 w.2)
          (fun w => dist w.1 w.2) (𝓝[<] T) ∧
        ∃ e : X ≃ₜ Y, LipschitzWith L e ∧ (∀ x : W, e (ι x) = f (i x)) ∧
          (∀ mark : X → Y, Continuous mark → (∀ x : W, mark (ι x) = f (i x)) → mark = e) ∧
          let U := fun t => (fun g : X → ℝ => g ∘ e.symm) '' V t
          let D₀ := fun y z => dist (e.symm y) (e.symm z)
          (∀ t y z, nativeHeatGap (U t) y z = nativeHeatGap (V t) (e.symm y) (e.symm z)) ∧
          TendstoUniformly (fun t (w : Y × Y) => nativeHeatGap (U t) w.1 w.2)
            (fun w => D₀ w.1 w.2) (𝓝[<] T) ∧
          ∀ δ : Y → Y → ℝ,
            (∀ y z, Tendsto (fun t => nativeHeatGap (U t) y z) (𝓝[<] T) (𝓝 (δ y z))) →
            D₀ = δ

private theorem chart_sampling_data {G R Y : Type*} [PseudoMetricSpace G]
    [MeasurableSpace G] [BorelSpace G] [MetricSpace R] [CompactSpace R]
    [MeasurableSpace R] [BorelSpace R] [MetricSpace Y]
    (j : G → R) (f : R → Y) (μ ρ : Measure G) [IsFiniteMeasure ρ]
    (mark : Completion G → Y) (L : ℝ≥0) (D θ : ℝ) (hj : Measurable j)
    (hf : Continuous f) (hD : 0 ≤ D) (hθ : 0 < θ)
    (hdom : ∀ B : Set G, MeasurableSet B → μ.real B ≤ D * ρ.real B ^ θ)
    (hgraph : ∀ y, nativeMarkedGraphCharts f y) (hconn : ∀ y, IsPreconnected {b | f b = y})
    (havg : ∀ z : Completion G, nativeFiberAverages j ρ
      (fun x => dist z (x : Completion G)) {b | f b = mark z}) :
    nativeScalarSamplingData j f μ mark L := by
  refine ⟨hj, ρ, D, θ, inferInstance, hD, hθ, hdom, ?_⟩
  intro z F
  obtain ⟨N, W, ν, b, C, e, h, hN, hN', hν, hb, hC, he, hh, hall⟩ := havg z
  obtain ⟨k, H, hk, hH, htube⟩ := native_marking_tube f (mark z) L N hf (hgraph _) hN'
  have hclose : ∀ᶠ r in 𝓝[>] (0 : ℝ), H * r ^ 2 ≤ r := by
    have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hu : Tendsto (fun r : ℝ => H * r) (𝓝[>] 0) (𝓝 0) := by simpa using ht.const_mul H
    filter_upwards [hu.eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with r hr hp
    rw [sq, ← mul_assoc]
    exact mul_le_of_le_one_left (le_of_lt hp) (le_of_lt hr)
  have hband := native_marking_bands ν (fun r (x : F) => W r x) b C h hh (by
    filter_upwards [hall, Ioo_mem_nhdsGT zero_lt_one] with r hr hp
    refine ⟨hr.1.comp measurable_subtype_coe, fun a => ⟨?_, hr.2.2.2.1 a⟩⟩
    intro x hx
    have hs : r ^ 2 ≤ r := by nlinarith [hp.1, hp.2]
    have hxN := mem_of_mem_nhds (hN' x x.property)
    refine (hr.2.2.1 x hxN a a.property (hx.le.trans hs)).trans ?_
    calc
      _ ≤ C / r * r ^ 2 := mul_le_mul_of_nonneg_left hx.le (div_nonneg hC.le hp.1.le)
      _ = C * r := by rw [sq, ← mul_assoc, div_mul_cancel₀ _ hp.1.ne'])
  obtain ⟨E₀, hE, hbnd⟩ := hband
  refine ⟨hconn _, ν, b, 2 * C, H, k, N, W, E₀, hν, hb, by positivity,
    hH, hk, hN, hE, ?_, ?_⟩
  · filter_upwards [hall, htube, hbnd, hclose, Ioo_mem_nhdsGT zero_lt_one]
      with r hr ht hband hc hp
    obtain ⟨hm, hcont, hl, _, n, w, U, hw, hi, hsum, _⟩ := hr
    have hd : Measurable (fun x : G => dist z (x : Completion G)) :=
      (continuous_const.dist (Completion.continuous_coe G)).measurable
    have hjn := hN.preimage hj
    have hg := native_chart_error (ρ.restrict (j ⁻¹' N)) _ _ n
      (fun i x => w i (j x)) (fun i x => U i (Real.log r) (j x)) _ hd (hm.comp hj) (by
        filter_upwards [ae_restrict_mem hjn] with x hx
        obtain ⟨hw', h1, hrep⟩ := hw (j x) hx
        have hle : Real.log r ≤ Real.log (Real.sqrt r) := by
          rw [Real.log_sqrt hp.1.le]
          linarith [Real.log_neg hp.1 hp.2]
        refine ⟨hw', h1, ?_⟩
        simpa only [Real.exp_log hp.1, Function.comp_apply] using hrep _ hle) hi hsum
    have hC' : C ≤ 2 * C := by linarith
    refine ⟨hm, hcont, hg.1, hg.2.trans (mul_le_mul_of_nonneg_right hC' (sq_nonneg _)),
      hband, fun x => ht (j x), ?_⟩
    intro x hx a ha
    exact (hl x hx a a.property (ha.trans hc)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC' hp.1.le) dist_nonneg)
  · intro A hA
    have hs := native_marking_scale F N W H C e hC he (by
      filter_upwards [hall, hclose] with r hr hc
      intro x hx p hp hxp
      obtain ⟨n, w, U, hw, _, _, hpot⟩ := hr.2.2.2.2
      obtain ⟨hw', h1, hrep⟩ := hw x hx
      exact ⟨n, fun i => w i x, fun i v => U i v x, hw', h1, hrep,
        hpot x hx p hp (hxp.trans hc)⟩) A hA
    refine ⟨_, hs.1, hs.2.mono ?_⟩
    exact fun _ hr x hx a => hr x hx a a.property

/-- Establish the sampler from the proper density and chart estimates
before using the marked heat conclusion on the same completion. -/
theorem native_graph_marked_heat {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeGraphMarkedHeatContract S := by
  intro hS α a T B q C W h φ v ψ μ hα ha hB hφ hR hlog hq hC hw hs ho hh hm hψ hp
    lc pm X ι G R Y _ _ _ _ _ _ j₀ f L η _ p q' H i ρ hj hpq hH hi hmap hf hl hd
    hgraph hconn havg
  obtain ⟨b, hab, hb⟩ := exists_between ha
  obtain ⟨_, _, _, _, _, _, _, _, hfinite, _⟩ := hlog a b hα hab hb
  have hμ : IsFiniteMeasure (μ a) := (hfinite a ⟨le_rfl, hab.le⟩).1
  obtain ⟨hρ, hvol, hθ, A, hA, hdom⟩ :=
    native_terminal_domination S hS a T B W h ha hB
      (fun _ ht => hφ.1 ⟨hα.trans_le ht.1, ht.2⟩)
      (fun t ht => hR t ⟨hα.trans ht.1, ht.2⟩) hμ hm j₀ η p q' H hj hpq hH hi hmap
  have hmeas : Measurable i :=
    hj.measurable.comp W.isOpenEmbedding'.measurableEmbedding.measurable
  refine native_marked_heat S hS α a T B q C W h φ v ψ hα ha hB hφ hR hlog hq hC hw
    hs ho hh hm hψ i f L hl hd ?_
  intro mark hmark hreg c hc
  have hdata := chart_sampling_data i f _ ρ mark L A _ hmeas hf hA hθ hdom hgraph hconn
    (havg mark hmark hreg)
  exact native_geometric_sampling i f _ mark L hdata c _ hc

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_graph_marked_heat))

end DifferentialGeometry.PDE.RicciFlow
end
