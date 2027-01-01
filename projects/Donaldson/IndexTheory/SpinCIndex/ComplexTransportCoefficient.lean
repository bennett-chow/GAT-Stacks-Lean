import IndexTheory.SpinCIndex.ComplexBundleCalculus
import IndexTheory.Analysis.BundleHeatCoefficientCoordinates
import IndexTheory.Connection.ConnectionLaplacianLinearity

/-!
# Complex scalars in the unchanged bundle transport recursion

The frame and potential below are complex linear. Their scalar restrictions
are passed to the existing real-base recursive construction. The coefficients
are not replaced by a different recursion or by a curvature polynomial.
-/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex

/-- Scalar restriction of a complex frame between possibly different fibers.
The pinned continuous-equivalence shortcut only covers endomorphisms; this
constructor retains the same forward map, inverse map and topology. -/
def complexFrameToRealEquiv {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (T : F ≃L[ℂ] G) : F ≃L[ℝ] G where
  toLinearEquiv := T.toLinearEquiv.restrictScalars ℝ
  continuous_toFun := T.continuous
  continuous_invFun := T.symm.continuous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℂ (V x)] [FiberBundle F V]

/-- The original real bundle recursion with the same complex frame and
potential, restricted in scalars only to match its existing interface. -/
def complexFrameTransportCoefficient
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (K : ∀ q, V q →L[ℂ] V q) (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q, F ≃L[ℂ] V q) (v : F) (k : ℕ) (q : M) : V q :=
  bundleHeatCoefficientInCoordinates g cov (fun y => (K y).restrictScalars ℝ)
    Φ Ψ J (fun y => complexFrameToRealEquiv (T y)) v k q

variable [T2Space M] [FiniteDimensional ℝ F]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Every finite original coefficient commutes with complex source scalars.
Only lower coefficients need local C² regularity. The same connection's
complex scalar rule, local domain maps and actual frame/potential are retained.
No smoothness outside the domain or integral convergence premise is needed
for this scalar identity. -/
theorem complexFrameTransportCoefficient_smul
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y →
      cov (c • σ) y = c • cov σ y)
    (K : ∀ q, V q →L[ℂ] V q) (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q, F ≃L[ℂ] V q)
    {U : Set E} {D : Set M} (hD : IsOpen D) (hstar : StarConvex ℝ 0 U)
    (hΦD : MapsTo Φ U D) (hΨU : MapsTo Ψ D U) (k : ℕ)
    (hσ : ∀ m < k, ∀ v : F, ContMDiffOn I (I.prod 𝓘(ℝ, F)) 2
      (fun q => (⟨q, complexFrameTransportCoefficient g cov K Φ Ψ J T v m q⟩ :
        TotalSpace F V)) D) (c : ℂ) (v : F) :
    ∀ q ∈ D, complexFrameTransportCoefficient g cov K Φ Ψ J T (c • v) k q =
      c • complexFrameTransportCoefficient g cov K Φ Ψ J T v k q := by
  induction k with
  | zero =>
    intro q _
    change (Real.sqrt (J (Ψ q)))⁻¹ • T q (c • v) =
      c • ((Real.sqrt (J (Ψ q)))⁻¹ • T q v)
    rw [map_smul, smul_comm]
  | succ k ih =>
    have ih' := ih (fun m hm => hσ m (Nat.lt_trans hm (Nat.lt_succ_self k)))
    let σ : F → ∀ q, V q := fun w => complexFrameTransportCoefficient g cov K Φ Ψ J T w k
    let f : F → E → F := fun w z => Real.sqrt (J z) • (T (Φ z)).symm
      (rawBundleConnLap g cov (σ w) (Φ z) - K (Φ z) (σ w (Φ z)))
    have hf (z : E) (hz : z ∈ U) : f (c • v) z = c • f v z := by
      have hp : Φ z ∈ D := hΦD hz
      have hlocal : ∀ᶠ y in 𝓝 (Φ z), σ (c • v) y = (c • σ v) y := by
        filter_upwards [hD.mem_nhds hp] with y hy
        exact ih' y hy
      have hlap := rawBundleConnLap_congr_of_eventuallyEq g cov hcov
        ((hσ k (Nat.lt_succ_self k) (c • v)).contMDiffAt (hD.mem_nhds hp)) hlocal
      have hlin := rawBundleConnLap_complex_smul_at g cov hcov hcomplex
        ((hσ k (Nat.lt_succ_self k) v).contMDiffAt (hD.mem_nhds hp)) c
      have hval : σ (c • v) (Φ z) = c • σ v (Φ z) := ih' _ hp
      change Real.sqrt (J z) • (T (Φ z)).symm
        (rawBundleConnLap g cov (σ (c • v)) (Φ z) - K (Φ z) (σ (c • v) (Φ z))) = _
      rw [hlap, hlin, hval, map_smul, ← smul_sub, map_smul, smul_comm]
    intro q hq
    have hrad : radialIntegral k (f (c • v)) (Ψ q) =
        c • radialIntegral k (f v) (Ψ q) := by
      unfold radialIntegral
      rw [← intervalIntegral.integral_smul]
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        simpa only [uIcc_of_le zero_le_one] using ht
      dsimp only
      rw [hf _ (hstar.smul_mem (hΨU hq) ht'.1 ht'.2), smul_comm]
    change (Real.sqrt (J (Ψ q)))⁻¹ • T q (radialIntegral k (f (c • v)) (Ψ q)) =
      c • ((Real.sqrt (J (Ψ q)))⁻¹ • T q (radialIntegral k (f v) (Ψ q)))
    rw [hrad, map_smul, smul_comm]

omit [VectorBundle ℂ F V] in
/-- Additivity of the original recursion on its local domain. Continuity of
the actual radial sources is needed here: a totalized integral is not additive
on arbitrary nonintegrable functions. -/
theorem complexFrameTransportCoefficient_add
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (K : ∀ q, V q →L[ℂ] V q) (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q, F ≃L[ℂ] V q)
    {U : Set E} {D : Set M} (hD : IsOpen D) (hstar : StarConvex ℝ 0 U)
    (hΦD : MapsTo Φ U D) (hΨU : MapsTo Ψ D U) (k : ℕ)
    (hσ : ∀ m < k, ∀ v : F, ContMDiffOn I (I.prod 𝓘(ℝ, F)) 2
      (fun q => (⟨q, complexFrameTransportCoefficient g cov K Φ Ψ J T v m q⟩ :
        TotalSpace F V)) D)
    (hsrc : ∀ m < k, ∀ v : F, ContinuousOn (fun z => Real.sqrt (J z) •
      (T (Φ z)).symm
        (rawBundleConnLap g cov (complexFrameTransportCoefficient g cov K Φ Ψ J T v m)
          (Φ z) - K (Φ z) (complexFrameTransportCoefficient g cov K Φ Ψ J T v m (Φ z)))) U)
    (v w : F) :
    ∀ q ∈ D, complexFrameTransportCoefficient g cov K Φ Ψ J T (v + w) k q =
      complexFrameTransportCoefficient g cov K Φ Ψ J T v k q +
        complexFrameTransportCoefficient g cov K Φ Ψ J T w k q := by
  induction k with
  | zero =>
    intro q _
    change (Real.sqrt (J (Ψ q)))⁻¹ • T q (v + w) =
      (Real.sqrt (J (Ψ q)))⁻¹ • T q v + (Real.sqrt (J (Ψ q)))⁻¹ • T q w
    rw [map_add, smul_add]
  | succ k ih =>
    have ih' := ih (fun m hm => hσ m (Nat.lt_trans hm (Nat.lt_succ_self k)))
      (fun m hm => hsrc m (Nat.lt_trans hm (Nat.lt_succ_self k)))
    let σ : F → ∀ q, V q := fun a => complexFrameTransportCoefficient g cov K Φ Ψ J T a k
    let f : F → E → F := fun a z => Real.sqrt (J z) • (T (Φ z)).symm
      (rawBundleConnLap g cov (σ a) (Φ z) - K (Φ z) (σ a (Φ z)))
    have hf (z : E) (hz : z ∈ U) : f (v + w) z = f v z + f w z := by
      have hp : Φ z ∈ D := hΦD hz
      have hlocal : ∀ᶠ y in 𝓝 (Φ z), σ (v + w) y = (σ v + σ w) y := by
        filter_upwards [hD.mem_nhds hp] with y hy
        exact ih' y hy
      have hlap := rawBundleConnLap_congr_of_eventuallyEq g cov hcov
        ((hσ k (Nat.lt_succ_self k) (v + w)).contMDiffAt (hD.mem_nhds hp)) hlocal
      have hlin := rawBundleConnLap_add_at g cov hcov
        ((hσ k (Nat.lt_succ_self k) v).contMDiffAt (hD.mem_nhds hp))
        ((hσ k (Nat.lt_succ_self k) w).contMDiffAt (hD.mem_nhds hp))
      have hval : σ (v + w) (Φ z) = σ v (Φ z) + σ w (Φ z) := ih' _ hp
      change Real.sqrt (J z) • (T (Φ z)).symm
        (rawBundleConnLap g cov (σ (v + w)) (Φ z) - K (Φ z) (σ (v + w) (Φ z))) = _
      rw [hlap, hlin, hval, map_add, add_sub_add_comm, map_add, smul_add]
    intro q hq
    have hint (a : F) : IntervalIntegrable (fun t : ℝ => t ^ k • f a (t • Ψ q))
        MeasureTheory.volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      have hc : ContinuousOn (fun t : ℝ => t ^ k • f a (t • Ψ q)) (Icc 0 1) :=
        (continuousOn_id.pow k).smul ((hsrc k (Nat.lt_succ_self k) a).comp
          (by fun_prop) (fun t ht => hstar.smul_mem (hΨU hq) ht.1 ht.2))
      simpa only [uIcc_of_le zero_le_one] using hc
    have hrad : radialIntegral k (f (v + w)) (Ψ q) =
        radialIntegral k (f v) (Ψ q) + radialIntegral k (f w) (Ψ q) := by
      unfold radialIntegral
      rw [← intervalIntegral.integral_add (hint v) (hint w)]
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        simpa only [uIcc_of_le zero_le_one] using ht
      dsimp only
      rw [hf _ (hstar.smul_mem (hΨU hq) ht'.1 ht'.2), smul_add]
    change (Real.sqrt (J (Ψ q)))⁻¹ • T q (radialIntegral k (f (v + w)) (Ψ q)) =
      (Real.sqrt (J (Ψ q)))⁻¹ • T q (radialIntegral k (f v) (Ψ q)) +
        (Real.sqrt (J (Ψ q)))⁻¹ • T q (radialIntegral k (f w) (Ψ q))
    rw [hrad, map_add, smul_add]

/-- The actual coefficient as a continuous complex-linear map in the source
fiber coordinate. Its values are definitionally the existing bundle recursion. -/
def complexFrameTransportCoefficientCLM
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y →
      cov (c • σ) y = c • cov σ y)
    (K : ∀ q, V q →L[ℂ] V q) (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q, F ≃L[ℂ] V q)
    {U : Set E} {D : Set M} (hD : IsOpen D) (hstar : StarConvex ℝ 0 U)
    (hΦD : MapsTo Φ U D) (hΨU : MapsTo Ψ D U) (k : ℕ)
    (hσ : ∀ m < k, ∀ v : F, ContMDiffOn I (I.prod 𝓘(ℝ, F)) 2
      (fun q => (⟨q, complexFrameTransportCoefficient g cov K Φ Ψ J T v m q⟩ :
        TotalSpace F V)) D)
    (hsrc : ∀ m < k, ∀ v : F, ContinuousOn (fun z => Real.sqrt (J z) •
      (T (Φ z)).symm
        (rawBundleConnLap g cov (complexFrameTransportCoefficient g cov K Φ Ψ J T v m)
          (Φ z) - K (Φ z) (complexFrameTransportCoefficient g cov K Φ Ψ J T v m (Φ z)))) U)
    (q : M) (hq : q ∈ D) : F →L[ℂ] V q := by
  letI : FiniteDimensional ℂ F := Module.Finite.of_restrictScalars_finite ℝ ℂ F
  exact LinearMap.toContinuousLinearMap
    { toFun := fun v => complexFrameTransportCoefficient g cov K Φ Ψ J T v k q
      map_add' := fun v w => complexFrameTransportCoefficient_add g cov hcov K Φ Ψ J T
        hD hstar hΦD hΨU k hσ hsrc v w q hq
      map_smul' := fun c v => complexFrameTransportCoefficient_smul g cov hcov hcomplex
        K Φ Ψ J T hD hstar hΦD hΨU k hσ c v q hq }

end IndexTheory.SpinCIndex
