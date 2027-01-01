import Continuation.SignatureChartMixedForcing.Observation

/-! The finite mixed contribution in the scalar chart equation has a single L² forcing. -/
noncomputable section
open Bundle Set TopologicalSpace MeasureTheory Smoothability DifferentialGeometry
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2 TauCeti
open scoped Manifold ContDiff Topology Distributions
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- For a finite family of fixed smooth fields, move all directional test derivatives onto
the weighted H¹ observations. The total resulting L² function is independent of the test. -/
theorem exists_sum_tensorObservation_chartDensity_forcing
    (g : SmoothRiemannianMetric I M) {k : ℕ} {ι : Type*} [Fintype ι]
    (N : ι → Tensor0SField ∞ k (I := I) (M := M)) (v : ι → E) (s : TensorH1Compl g 0 k)
    (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
    (hi : ∀ x ∈ K, I.IsInteriorPoint x) (V Ω : Opens E) (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K)
    {L : Set E} (hL : IsCompact L) (hVL : (V : Set E) ⊆ L) (hLΩ : L ⊆ Ω) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let μ := (Module.finBasis ℝ E).addHaar
    let J := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y)
    let t := fun j => tensorL2ChartObservation g (N j) a hK ha Ω hΩ
      (TensorH1ComplToTensorL2 g 0 k s)
    ∃ F : Lp ℝ 2 (μ.restrict V), ∀ φ : 𝓓(V, ℝ),
      (∑ j, ∫ y in (V : Set E), J y * lineDeriv ℝ (φ : E → ℝ) y (v j) * t j y ∂μ) =
        -(∫ y in (V : Set E), φ y * F y ∂μ) := by
  classical
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let μ := (Module.finBasis ℝ E).addHaar
  let J := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y)
  let t := fun j => tensorL2ChartObservation g (N j) a hK ha Ω hΩ
    (TensorH1ComplToTensorL2 g 0 k s)
  have hsingle (j : ι) : ∃ F : Lp ℝ 2 (μ.restrict V),
      HasWeakLineDerivOn μ V (fun y => J y * t j y) F (v j) ∧
      ∀ φ : 𝓓(V, ℝ),
        (∫ y in (V : Set E), J y * fderiv ℝ (φ : E → ℝ) y (v j) * t j y ∂μ) =
          -(∫ y in (V : Set E), φ y * F y ∂μ) := by
    obtain ⟨_, _, hforce⟩ :=
      exists_tensorObservation_chartDensity_forcing g (N j) a hK ha hi V Ω hΩ hL hVL hLΩ
    obtain ⟨F, _, hw, he⟩ := hforce s (v j)
    exact ⟨F, hw, he⟩
  choose F hw he using hsingle
  let f := fun y => ∑ j, F j y
  have hf : MemLp f 2 (μ.restrict V) := memLp_finsetSum _ fun j _ => Lp.memLp (F j)
  refine ⟨hf.toLp f, fun φ => ?_⟩
  have hright (j) : IntegrableOn (fun y => φ y * F j y) V μ :=
    (integrable_smul_of_locallyIntegrableOn (hw j).locallyIntegrableOn_deriv φ).integrableOn
  calc
    _ = ∑ j, ∫ y in (V : Set E), J y * fderiv ℝ (φ : E → ℝ) y (v j) * t j y ∂μ :=
      Finset.sum_congr rfl fun j _ => integral_congr_ae <| Filter.Eventually.of_forall fun y => by
        change J y * lineDeriv ℝ (φ : E → ℝ) y (v j) * t j y =
          J y * fderiv ℝ (φ : E → ℝ) y (v j) * t j y
        rw [(φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv]
    _ = ∑ j, -(∫ y in (V : Set E), φ y * F j y ∂μ) := Finset.sum_congr rfl fun j _ => he j φ
    _ = -(∫ y in (V : Set E), ∑ j, φ y * F j y ∂μ) := by
      rw [Finset.sum_neg_distrib, integral_finsetSum _ fun j _ => hright j]
    _ = _ := by
      apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with y hy
      change (∑ j, φ y * F j y) = φ y * hf.toLp f y
      rw [hy]
      exact (Finset.mul_sum _ _ _).symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
