/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalCorrectionActionVolterra
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotentialPointwise
import RicciFlow.Geometry.Operator.ScalarGeneratorAdd

/-!
# The actual classical solution for continuous initial data

The original identity-extended parametrix action plus the original correction
potential has exactly the prescribed continuous initial data. Its positive-gap
spatial slices are finite-smooth and its genuine time derivative is the
canonical scalar generator, including the terminal within-slab derivative.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open RicciFlow.Geometry.Operator
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- The constructed solution for original continuous initial data. -/
def NormalParametrixAtlas.continuousDataSolution
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) {J₀ J : Set ℝ} (d : NormalParametrixAtlas b g Q J₀ J)
    (N : ℕ) (a z s t : ℝ) (φ : M → ℝ) (x : M) : ℝ :=
  d.extendedAction b g Q N s t φ x + d.heatPotential b g Q N s t
    (fun r => d.correctionAction b q₀ g Q N a z s r φ) x

omit [I.Boundaryless] in
/-- The actual initial value is precisely the original input. -/
theorem NormalParametrixAtlas.continuousDataSolution_initial
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) {J₀ J : Set ℝ} (d : NormalParametrixAtlas b g Q J₀ J)
    (N : ℕ) (a z s : ℝ) (φ : M → ℝ) :
    d.continuousDataSolution b q₀ g Q N a z s s φ = φ := by
  funext x
  simp only [continuousDataSolution, extendedAction, ite_true, heatPotential,
    intervalIntegral.integral_same, add_zero]

/-- Continuous initial data give a genuine classical positive-gap solution.
No spatial derivative or time compatibility condition is required of the input. -/
theorem NormalParametrixAtlas.continuousDataSolution_classical
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {m N : ℕ}
    (hN : ((m + 2 : ℕ) : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s : ℝ} (hs : s ∈ Icc a z) (hsz : s < z) (φ : M → ℝ) (hφ : Continuous φ) :
    (∀ t ∈ Ioc s z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ)
      (d.continuousDataSolution b q₀ g Q N a z s t φ)) ∧
    ∀ t ∈ Ioc s z, ∀ x : M,
      HasDerivWithinAt (fun r => d.continuousDataSolution b q₀ g Q N a z s r φ x)
        (laplacianSubPotential (g t) (Q t)
          (d.continuousDataSolution b q₀ g Q N a z s t φ) x) (Icc s z) t := by
  have hN₀ : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 :=
    lt_of_le_of_lt (Nat.cast_nonneg (m + 2)) hN
  have hN1 : 1 ≤ N := by
    have hp : (0 : ℝ) < (N : ℝ) := hN₀.trans_le (sub_le_self _ (by positivity))
    have : 0 < N := by exact_mod_cast hp
    omega
  have hsub : Icc s z ⊆ Icc a z := Icc_subset_Icc hs.1 le_rfl
  obtain ⟨_, hA, hcA⟩ := d.correctionAction_regular b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀ hs φ hφ
  let f := fun r => d.correctionAction b q₀ g Q N a z s r φ
  have hf : ∀ r ∈ Icc s z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (f r) :=
    fun r hr => hA r (hsub hr)
  have hc : Continuous (fun r : Icc s z => finiteChartJetObservation d.cores (m + 2)
      (f r.val) (hf r.val r.property)) :=
    hcA.comp (continuous_subtype_val.subtype_mk (fun r : Icc s z => hsub r.property))
  obtain ⟨hV, hdV⟩ := d.heatPotential_pointwise_duhamel b g hJ₀ hg Q hQ hJ hJJ₀
    N m hN1 hsz (hsub.trans hKJ) f hf hc
  let U := fun t => normalParametrixOperator g d.coefficients d.domain d.radius N s t φ
  have hU (t : ℝ) (ht : t ∈ Ioc s z) : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (U t) :=
    contMDiff_parameter_slice (V := ℝ) (m := (m + 2 : ℕ))
      (f := fun t x => U t x)
      ((d.contMDiffOn_operator_fixed_earlier b g Q hJ N s φ hφ).of_le (by simp))
      ⟨hKJ (hsub ⟨ht.1.le, ht.2⟩), ht.1⟩
  have he (t : ℝ) (ht : s < t) : d.extendedAction b g Q N s t φ = U t := by
    simp only [extendedAction, ite_eq_right ht.ne, U]
  refine ⟨?_, ?_⟩
  · intro t ht
    change ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ)
      (d.extendedAction b g Q N s t φ + d.heatPotential b g Q N s t f)
    rw [he t ht.1]
    exact (hU t ht).add (hV t ⟨ht.1.le, ht.2⟩)
  · intro t ht x
    have hst : t ∈ Icc s z := ⟨ht.1.le, ht.2⟩
    have hdU := d.hasDerivAt_operator_generator b g Q hJ N s φ hφ
      (hKJ (hsub hst)) ht.1 x
    have hdE : HasDerivAt (fun r => d.extendedAction b g Q N s r φ x)
        (laplacianSubPotential (g t) (Q t) (U t) x +
          normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ x) t := by
      apply hdU.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ht.1] with r hr
      exact congrFun (he r hr) x
    have hd := hdE.hasDerivWithinAt.add (hdV t hst x)
    have hcan := d.correctionAction_volterra b q₀ g hJ₀ hJ hg Q hQ hN₀ hKJ hJJ₀
      hs (hsub hst) ht.1 φ hφ x
    have hgen := congrFun (laplacianSubPotential_add (g t) (Q t)
      ((hU t ht).of_le (by simp)) ((hV t hst).of_le (by simp))) x
    apply hd.congr_deriv
    change (laplacianSubPotential (g t) (Q t) (U t) x +
      normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ x) +
      (f t x + laplacianSubPotential (g t) (Q t) (d.heatPotential b g Q N s t f) x +
        d.residualPotential b g Q N s t f x) =
      laplacianSubPotential (g t) (Q t)
        (d.extendedAction b g Q N s t φ + d.heatPotential b g Q N s t f) x
    rw [he t ht.1, hgen]
    change normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ x +
      f t x + d.residualPotential b g Q N s t f x = 0 at hcan
    simp only [Pi.add_apply]
    linarith

end HeatParametrix
