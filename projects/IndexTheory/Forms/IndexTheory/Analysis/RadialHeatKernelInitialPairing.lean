import IndexTheory.Analysis.FramedGaussianBanachApproximation
import IndexTheory.Analysis.TwoFormHeatKernelPairingContinuity
import IndexTheory.Geometry.RadialHeatCoefficient

/-! # The static heat-kernel pairing of actual radial coefficients

The Gaussian output is integrated only after applying the actual positive-time
kernel into its fixed output fiber. This does not assert an L² initial value for
a delta column, nor the time-shifted pairing required for Duhamel.
-/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

omit [CompactSpace M] [T2Space (TangentBundle I M)] in
private theorem finite_radial_smooth_domain (g : SmoothRiemannianMetric I M)
    (p : M) (N : ℕ) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ j ≤ N,
      ∀ a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
      ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun y => (⟨y, radialHeatCoefficientSection g p j a y⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) U := by
  induction N with
  | zero =>
    obtain ⟨U,hU,hpU,_,hs⟩ := radialHeatCoefficientSection_contMDiffOn g p 0
    exact ⟨U,hU,hpU,fun j hj a => by simpa only [Nat.le_zero.mp hj] using hs a⟩
  | succ N ih =>
    obtain ⟨U,hU,hpU,hs⟩ := ih
    obtain ⟨V,hV,hpV,_,ht⟩ := radialHeatCoefficientSection_contMDiffOn g p (N+1)
    refine ⟨U ∩ V,hU.inter hV,⟨hpU,hpV⟩,fun j hj a => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact (ht a).mono inter_subset_right
    · exact (hs j (Nat.le_of_lt_succ hj) a).mono inter_subset_left

omit [CompactSpace M] [T2Space (TangentBundle I M)] in
private theorem smooth_radial_cutoff (g : SmoothRiemannianMetric I M)
    (p : M) {U : Set M} (hU : IsOpen U) (j : ℕ)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    (hS : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y,radialHeatCoefficientSection g p j a y⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) U)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hs : tsupport χ ⊆ U) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y,χ y • radialHeatCoefficientSection g p j a y⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) := by
  intro y
  by_cases hy : y ∈ tsupport χ
  · exact hχ.contMDiffAt.smul_section (hS.contMDiffAt (hU.mem_nhds (hs hy)))
  · have hzero := notMem_tsupport_iff_eventuallyEq.mp hy
    have h0 : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun z => (⟨z,0⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ))) y :=
      (contMDiff_zeroSection ℝ
        (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ)).contMDiffAt
    apply h0.congr_of_eventuallyEq
    filter_upwards [hzero] with z hz
    change χ z = 0 at hz
    simp only [hz,zero_smul]

/-- Gaussian averaging of the actual radial coefficients, after applying the
actual positive-time kernel, has the correct initial value in its fixed output
fiber. A squared smooth cutoff supplies global smooth coefficient extensions. -/
theorem exists_tendsto_integral_twoFormHeatKernel_radial_gaussian
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (p : M) (N : ℕ) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ (framedExpDiffeo g p).target ∧
      ∀ (χ : M → ℝ), ContMDiff I 𝓘(ℝ,ℝ) ∞ χ → χ p = 1 → tsupport χ ⊆ U →
      ∀ (t : ℝ) (ht : 0 < t) (x : M) (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ),
      Tendsto (fun s : ℝ => ∫ y,
        twoFormHeatKernel g o t ht x y
          ((χ y ^ 2 * DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
            (-((framedExpDiffeo g p).symm y))) •
            (∑ j ∈ Finset.range (N+1), s^j • radialHeatCoefficientSection g p j a y))
        ∂riemannianVolumeMeasure (I := I) (M := M) g)
        (𝓝[>] 0) (𝓝 (twoFormHeatKernel g o t ht x p a)) := by
  obtain ⟨V,hV,hpV,hVcoef⟩ := finite_radial_smooth_domain g p N
  let U := V ∩ (framedExpDiffeo g p).target
  have hpT : p ∈ (framedExpDiffeo g p).target := by
    simpa only [framedExp_zero] using
      (framedExpDiffeo g p).map_source (zero_mem_framedExp_source g p)
  refine ⟨U,hV.inter (framedExpDiffeo g p).open_target,⟨hpV,hpT⟩,
    inter_subset_right,fun χ hχ hχp hs t ht x a => ?_⟩
  let α : ℕ → DifferentialForm I M 2 := fun j => if hj : j ≤ N then
    ⟨fun y => χ y • radialHeatCoefficientSection g p j a y,
      smooth_radial_cutoff g p hV j a (hVcoef j hj a) χ hχ
        (hs.trans inter_subset_left)⟩ else 0
  have hα (j : ℕ) (hj : j ≤ N) (y : M) :
      α j y = χ y • radialHeatCoefficientSection g p j a y := by
    simp only [α,dite_eq_left hj]
    rfl
  let A : ℕ → M → (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
    fun j y => twoFormHeatKernel g o t ht x y (α j y)
  have hlim := tendsto_integral_manifold_gaussian_smul_polynomial
    g p N χ A hχ.continuous (HasCompactSupport.of_compactSpace χ) hχp
      (hs.trans inter_subset_right)
      (fun j _ => continuous_twoFormHeatKernel_apply g o t ht x (α j))
  have hA0 : A 0 p = twoFormHeatKernel g o t ht x p a := by
    dsimp only [A]
    rw [hα 0 (Nat.zero_le N) p,radialHeatCoefficientSection_zero,
      radialHeatLeadingSection_center,hχp,one_smul]
  rw [hA0] at hlim
  apply hlim.congr'
  filter_upwards with s
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    simp only [A,map_smul,map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hα j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) y]
    simp only [map_smul,smul_smul]
    congr 1
    ring

end IndexTheory.Analysis
