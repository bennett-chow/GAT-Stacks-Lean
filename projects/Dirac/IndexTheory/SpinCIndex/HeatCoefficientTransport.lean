import IndexTheory.SpinCIndex.HeatCoefficientRegularity
import IndexTheory.SpinCIndex.TransportSourceRegularity
import IndexTheory.Analysis.BundleHeatCoefficientTransport
import IndexTheory.SpinCIndex.RadialFrameParallel

/-! # Actual radial equations of the supplied-chart heat recursion

Derive the leading and successor radial transport identities for the SAME
coframe, chart/inverse, positive density and connection-Laplacian recursion.
Frame parallelism on the entire segment follows from its radial gauge and
zero center connection. Successor-source regularity follows from the actual
smooth coefficient; neither source differentiability nor coefficient
transport is supplied as a desired-conclusion hypothesis. Moving-center
uniformity and geometric identification of the potential remain separate.
-/

noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- The actual successor recursion satisfies its radial equation on the
whole closed segment, with source regularity and frame parallelism derived. -/
theorem bundleHeatCoefficientInChart_successor_transport
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {K : ∀ y, V y →L[ℝ] V y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hstar : StarConvex ℝ 0 Φ.source)
    {J : E → ℝ} (hJ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ J Φ.source)
    (hJpos : ∀ v ∈ Φ.source, 0 < J v)
    (q : ∀ y, V y ≃ₗᵢ[ℝ] F)
    (hq : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : TotalSpace F V => (z.proj, q z.proj z.snd)) (TotalSpace.proj ⁻¹' Φ.target))
    (hqi : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : M × F => (⟨z.1, (q z.1).symm z.2⟩ : TotalSpace F V)) (Φ.target ×ˢ univ))
    (hrad : ∀ z ∈ Φ.source, pulledColumnConnectionForm cov q Φ z z = 0)
    (hcenter : columnConnectionForm cov q (Φ 0) = 0)
    (a : F) (n : ℕ) {v : E} (hv : v ∈ Φ.source) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let T := fun y => (q y).symm.toContinuousLinearEquiv
    let C := bundleHeatCoefficientInCoordinates g cov K Φ Φ.symm J T a
    J (t • v) •
      (t • cov.derivAlongWithin (fun s => Φ (s • v))
        (fun s => C (n+1) (Φ (s • v))) (Icc (0:ℝ) 1) t +
        ((n:ℝ)+1) • C (n+1) (Φ (t • v))) +
      (t * derivWithin (fun s : ℝ => J (s • v)) (Icc (0:ℝ) 1) t / 2) •
        C (n+1) (Φ (t • v)) =
      J (t • v) • (rawBundleConnLap g cov (C n) (Φ (t • v)) -
        K (Φ (t • v)) (C n (Φ (t • v)))) := by
  let T := fun y => (q y).symm.toContinuousLinearEquiv
  have hcoef := contMDiffOn_bundleHeatCoefficientInChart g cov hcov hK Φ hstar hJ hJpos
    (fun y => (q y).toContinuousLinearEquiv) hq hqi a n
  have hsource := contMDiffOn_transportCoefficientSource g cov hcov Φ.open_target hcoef
    hK.contMDiffOn (T := T) (contMDiffOn_coframe_hom_of_map
      (fun y => (q y).toContinuousLinearEquiv) hq)
    Φ.contMDiffOn (fun _ hz => Φ.map_source hz) hJ hJpos
  have hmem (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : s • v ∈ Φ.source :=
    hstar.smul_mem hv hs.1 hs.2
  have hcurve : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun s : ℝ => Φ (s • v)) (Icc 0 1) :=
    Φ.contMDiffOn.comp
      (by exact (show ContDiff ℝ ∞ (fun s : ℝ => s • v) by fun_prop).contMDiff.contMDiffOn) hmem
  have hframe (b : F) : MDifferentiableOn 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,F))
      (fun s => (⟨Φ (s • v), T (Φ (s • v)) b⟩ : TotalSpace F V)) (Icc (0:ℝ) 1) :=
    (hqi.comp (hcurve.prodMk contMDiffOn_const)
      (fun s hs => ⟨Φ.map_source (hmem s hs), mem_univ b⟩)).mdifferentiableOn (by simp)
  have hsections (b : F) : ContMDiffOn I (I.prod 𝓘(ℝ,F)) 1
      (fun y => (⟨y, (q y).symm b⟩ : TotalSpace F V)) Φ.target :=
    (hqi.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ hy => ⟨hy, mem_univ b⟩)).of_le (by simp)
  exact bundleHeatCoefficientInCoordinates_transport g cov K Φ Φ.symm J T a n
    Φ.open_source hstar (fun z hz => Φ.left_inv hz) (hJ.contDiffOn.of_le (by simp)) hJpos
    (hsource.contDiffOn.of_le (by simp)) hv hframe
    (fun b s hs => inverseFrame_parallel_of_radial_gauge cov q Φ hstar hsections hrad hcenter hv b hs) ht


omit [I.Boundaryless] [T2Space M] in
/-- The actual leading coefficient satisfies its weighted radial equation;
the derivative of its constant source vector is zero. -/
theorem bundleHeatCoefficientInChart_zero_transport
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (K : ∀ y, V y →L[ℝ] V y)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hstar : StarConvex ℝ 0 Φ.source)
    {J : E → ℝ} (hJ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ J Φ.source)
    (hJpos : ∀ v ∈ Φ.source, 0 < J v)
    (q : ∀ y, V y ≃ₗᵢ[ℝ] F)
    (hqi : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : M × F => (⟨z.1, (q z.1).symm z.2⟩ : TotalSpace F V)) (Φ.target ×ˢ univ))
    (hrad : ∀ z ∈ Φ.source, pulledColumnConnectionForm cov q Φ z z = 0)
    (hcenter : columnConnectionForm cov q (Φ 0) = 0)
    (a : F) {v : E} (hv : v ∈ Φ.source) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let T := fun y => (q y).symm.toContinuousLinearEquiv
    let C := bundleHeatCoefficientInCoordinates g cov K Φ Φ.symm J T a
    J (t • v) • cov.derivAlongWithin (fun s => Φ (s • v))
        (fun s => C 0 (Φ (s • v))) (Icc (0:ℝ) 1) t +
      (derivWithin (fun s : ℝ => J (s • v)) (Icc (0:ℝ) 1) t / 2) •
        C 0 (Φ (t • v)) = 0 := by
  let T := fun y => (q y).symm.toContinuousLinearEquiv
  have hmem (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : s • v ∈ Φ.source :=
    hstar.smul_mem hv hs.1 hs.2
  have hcurve : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun s : ℝ => Φ (s • v)) (Icc 0 1) :=
    Φ.contMDiffOn.comp
      (by exact (show ContDiff ℝ ∞ (fun s : ℝ => s • v) by fun_prop).contMDiff.contMDiffOn) hmem
  have hframe (b : F) : MDifferentiableOn 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,F))
      (fun s => (⟨Φ (s • v), T (Φ (s • v)) b⟩ : TotalSpace F V)) (Icc (0:ℝ) 1) :=
    (hqi.comp (hcurve.prodMk contMDiffOn_const)
      (fun s hs => ⟨Φ.map_source (hmem s hs), mem_univ b⟩)).mdifferentiableOn (by simp)
  have hsections (b : F) : ContMDiffOn I (I.prod 𝓘(ℝ,F)) 1
      (fun y => (⟨y, (q y).symm b⟩ : TotalSpace F V)) Φ.target :=
    (hqi.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ hy => ⟨hy, mem_univ b⟩)).of_le (by simp)
  have hJt : DifferentiableAt ℝ (fun s : ℝ => J (s • v)) t := by
    exact ((hJ.contDiffOn.contDiffAt (Φ.open_source.mem_nhds (hmem t ht))).differentiableAt
      (by simp)).comp t (by fun_prop)
  have huniq := uniqueDiffOn_Icc zero_lt_one t ht
  have hconst : derivWithin (fun _ : ℝ => a) (Icc (0:ℝ) 1) t = 0 :=
    (hasDerivWithinAt_const t (Icc (0:ℝ) 1) a).derivWithin huniq
  have hcoef (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      bundleHeatCoefficientInCoordinates g cov K Φ Φ.symm J T a 0 (Φ (s • v)) =
        (Real.sqrt (J (s • v)))⁻¹ • T (Φ (s • v)) a := by
    change (Real.sqrt (J (Φ.symm (Φ (s • v)))))⁻¹ • T (Φ (s • v)) a = _
    exact congrArg (fun w => (Real.sqrt (J w))⁻¹ • T (Φ (s • v)) a)
      (Φ.left_inv (hmem s hs))
  have hweight := cov.derivAlongWithin_parallel_family_inv_sqrt
    (γ := fun s => Φ (s • v)) (T := fun s => (T (Φ (s • v))).toContinuousLinearMap)
    (a := fun _ : ℝ => a) (J := fun s => J (s • v))
    (fun b => hframe b t ht)
    (fun b => inverseFrame_parallel_of_radial_gauge cov q Φ hstar hsections hrad hcenter hv b ht)
    (differentiableWithinAt_const a) hJt.differentiableWithinAt (hJpos _ (hmem t ht)) huniq
  change J (t • v) • cov.derivAlongWithin (fun s => Φ (s • v))
      (fun s => (Real.sqrt (J (s • v)))⁻¹ • T (Φ (s • v)) a) (Icc (0:ℝ) 1) t +
      (derivWithin (fun s : ℝ => J (s • v)) (Icc (0:ℝ) 1) t / 2) •
        ((Real.sqrt (J (t • v)))⁻¹ • T (Φ (t • v)) a) =
      Real.sqrt (J (t • v)) • T (Φ (t • v))
        (derivWithin (fun _ : ℝ => a) (Icc (0:ℝ) 1) t) at hweight
  rw [← cov.derivAlongWithin_congr hcoef (hcoef t ht), ← hcoef t ht, hconst,
    ContinuousLinearEquiv.map_zero, smul_zero] at hweight
  exact hweight

end IndexTheory.SpinCIndex
