/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLongitudinalGeometry
import OriginalLongitudinalSelectionSources

/-! # Longitudinal witnesses from affine and log geometry -/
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

open UniformSpace
local notation "II" => 𝓘(ℝ, E)

/-- No heat, trace, curvature action, or comparison metric is supplied
on the completion. All estimates below use one and the same k. -/
def nativeLongitudinalGeometryContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (α a T B q C : ℝ) (W : TopologicalSpace.Opens M)
      (h : SmoothRiemannianMetric II W) (φ v : ℝ → C^∞⟮II, M; ℝ⟯) (ψ : M → ℝ),
    let n : ℝ := Module.finrank ℂ E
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
      let e := fun s => riemannianEDistOf (S.family.metric s)
      let unit := fun s (f : M →ᵇ ℝ) => ∀ u v, edist (f u) (f v) ≤ e s u v
      let H := fun s (f : M →ᵇ ℝ) z => ∫ x, f x ∂nativeRowMeasure (μ s) (k s z)
      let Y := fun s => {g : X → ℝ | ∃ f, unit s f ∧ H s f = g}
      ∃ J : X → C(X, ℝ), let p := Set.rangeFactorization J
        Function.Surjective p ∧ LipschitzWith 1 p ∧ CompactSpace (Set.range J) ∧
        (∀ x y : Set.range J, ∃ γ : ℝ → Set.range J,
          LipschitzWith 1 γ ∧ γ 0 = x ∧ γ (dist x y) = y ∧
          ∀ s ∈ Icc (0 : ℝ) (dist x y), ∀ t ∈ Icc (0 : ℝ) (dist x y),
            dist (γ s) (γ t) = |s - t|) ∧
        (∀ x y, J x y = dist (p x) (p y)) ∧
        (∀ x y : G, Tendsto (fun t => e t (j x) (j y)) (𝓝[<] T) (𝓝 (edist (p x) (p y)))) ∧
        (∀ᶠ s in 𝓝[<] T, ∀ f, unit s f → ∀ x y,
          dist (H s f x) (H s f y) ≤ dist (p x) (p y)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T, ∀ x, ∃ (z : G) (f : M →ᵇ ℝ), unit t f ∧
          (∀ u, f u = (e t (j z) u).toReal) ∧ ∀ y, |H t f y - dist (p x) (p y)| ≤ ε) ∧
        TendstoUniformly (fun t (p : X × X) => nativeHeatGap (Y t) p.1 p.2)
          (fun w => dist (p w.1) (p w.2)) (𝓝[<] T) ∧
        (Function.Injective p ∧ ∀ x y, dist (p x) (p y) ≤ dist x y ∧
          dist x y ≤ Real.sqrt n * dist (p x) (p y)) ∧
        (Module.finrank ℂ E = 1 → Isometry p) ∧
        nativeLongitudinalInputs S G j p W a T k P ∧
        (∀ x y : X, let l := dist (p x) (p y)
          ∃ γ : ℝ → X, LipschitzWith (Real.sqrt n).toNNReal γ ∧ γ 0 = x ∧ γ l = y ∧
            (∀ s ∈ Icc 0 l, ∀ t ∈ Icc 0 l, dist (p (γ s)) (p (γ t)) = |s - t|) ∧
            (0 < l → nativeLongitudinalWitnesses S G j a T l γ
              (fun z r => nativeRowMeasure (μ r) (k r z)))) ∧
        (∀ z, let ν := fun r => nativeRowMeasure (μ r) (k r z)
          let g := S.family.metric
          let A := fun r => ∫ x, tensorSq (g r) (ricciBilinear (g r)) x ∂ν r
          let m : ℝ := Module.finrank ℝ E
          ∀ c₁ c₂ l : ℝ, 0 < c₁ → c₁ < c₂ → 0 < l → a ≤ T - c₂ * l →
            l * (∫ t in Ioc (T - c₂ * l) (T - c₁ * l), A t) ≤ m / (4 * c₁) + B * l / 2) ∧
        ∃ τ : ℝ → M → ℝ,
          (∀ r, ∀ x : W, τ r x = nativeMixedTrace ((S.family.metric r).restrictOpen W) h x) ∧
          ∀ z, let ν := fun r => nativeRowMeasure (μ r) (k r z)
            ∀ s ∈ Ico a T, nativeJointTraceBound s T n B ν
              (fun x => (T - s) * v s x + φ s x - ψ x + B * (T - s) ^ 2) τ

/-- Construct the heat before selecting projected segments. In
particular no independent choices of pole densities enter the trace,
longitudinal or Ricci estimates. -/
theorem native_longitudinal_geometry {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeLongitudinalGeometryContract S := by
  intro hS α a T B q C W h φ v ψ n μ hα ha hB hφ hR hlog hq hC hw hs ho hh hm hψ hp
    lc pm X ι G
  have sub (t : ℝ) (ht : t ∈ Ico a T) : t ∈ Ioo α T := ⟨hα.trans_le ht.1, ht.2⟩
  have sub' : Ioo a T ⊆ Ioo α T := fun _ ht => ⟨hα.trans ht.1, ht.2⟩
  have htail : nativeAffinePotentialPath S a T φ v := by
    obtain ⟨hr, hk, hu, ht, ⟨g, H, hd⟩, ⟨A, χ, he⟩, ⟨N, hN, hn⟩, hv⟩ := hφ
    refine ⟨sub'.trans hr, fun t h' => hk t (sub' h'), ?_, fun t h' => ht t (sub' h'),
      ⟨g, H, fun t h' => hd t (sub' h')⟩, ⟨A, χ, fun t h' => he t (sub' h')⟩,
      ⟨N, hN, fun t h' => hn t ⟨hα.le.trans h'.1, h'.2⟩⟩, ?_⟩
    · intro Y hY
      refine ⟨(hu Y hY).1.mono ?_, (hu Y hY).2.mono ?_⟩
      · exact fun _ h' => ⟨⟨hα.le.trans h'.1.1, h'.1.2⟩, h'.2⟩
      · exact fun _ h' => ⟨sub' h'.1, h'.2⟩
    · intro b hb
      obtain ⟨K, hK, hbound⟩ := hv b (sub' hb)
      exact ⟨K, hK, fun r hr' => hbound r ⟨hα.le.trans hr'.1, hr'.2⟩⟩
  obtain ⟨hg, hu⟩ := native_variance_from_geometry S hS α T B φ v hB hφ hR hlog
  obtain ⟨K₀, hK₀, hsm⟩ := (hu a hα ha).2 inferInstance q C hq hC hs
  let A := fun r t : ℝ => K₀ / (t - r) ^ (q / (q - 1))
  let K := fun r : ℝ => A r T
  have hsup : ∀ᶠ t in 𝓝[<] T, nativeSupportAll (S.family.metric t) (1 - 1 / q) C := by
    filter_upwards [Ioo_mem_nhdsLT ha] with t ht using hs t ht
  have hsc (r : ℝ) (hr : r ∈ Ioo a T) (x : M) : -B ≤ metricScalarAt (S.family.metric r) x :=
    hR r (sub' hr) x
  obtain ⟨hX, j, hj, P, F, k, hk, hν, J, hsur, hlip, hcp, hgeo, hJ, hd, hunit, htest,
      hlim, hfin, hone, htrace⟩ :=
    native_completed_quotient S hS α a T B q C W h φ v ψ A K hα ha hB hg hsm htail hsc
      hq hC hw hsup ho hh hm hψ
  let : CompactSpace X := hX
  let p := Set.rangeFactorization J
  have hG : Dense G := (Completion.denseRange_coe : DenseRange ι)
  obtain ⟨hop, _, _⟩ := native_terminal_completion S hS a T B q C W h ha hB hq hC
    (fun r hr => hg.1 (sub r hr)) hsc (hk a ⟨le_rfl, ha⟩).1.2.2.2.2.1 hsup ho hm
  have hdata : nativeLongitudinalInputs S G j p W a T k P := by
    refine ⟨hd, ?_, fun z => (hν z).1⟩
    intro t ht
    have hac : μ t ≪ μ a := by
      dsimp only [μ]
      rw [riemannianVolumeMeasure_eq_withDensity (S.family.metric a) (S.family.metric t)]
      exact withDensity_absolutelyContinuous _ _
    obtain ⟨hc, _, hf, he, hforce⟩ := hk t ⟨ht.1.le, ht.2⟩
    exact ⟨hc, hac.ae_le hw, hop t ht, hforce, F t, K t, hf, he⟩
  refine ⟨hX, j, hj, K₀, hK₀, P, F, k, hk, hν, J, hsur, hlip, hcp, hgeo, hJ, hd, hunit,
    htest, hlim, hfin, hone, hdata, ?_, ?_, htrace⟩
  · intro x y l
    obtain ⟨γ, hγ, h0, hl, he⟩ := native_segment_lift p (Real.sqrt n) hsur hfin.1
      (fun x y => (hfin.2 x y).2) hgeo x y
    exact ⟨γ, hγ, h0, hl, he, fun hpos =>
      native_longitudinal_witnesses S G j p hS hG hlip.continuous a T l W γ k P
        ha hpos he hdata hunit htest⟩
  · intro z ν
    exact (native_row_ricci_action S hS a T B ν P (hν z).1 hB
      (fun t ht => hR t (sub t ht)) (fun s h' => (hk s h').2.2.2.2)).2

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_longitudinal_geometry))

end DifferentialGeometry.PDE.RicciFlow
end
