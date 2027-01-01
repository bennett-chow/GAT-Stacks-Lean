import RicciFlow.VolumeDichotomy.CanonicalHeatCoordinate
import RicciFlow.VolumeDichotomy.CanonicalCylinder
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Solution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarLaplacian
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.IntrinsicDerivation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalBall
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

/-! Scalar-scale derivative estimates from the proved local Shi theorem.

Reference: Chow, *Ricci Solitons*, GSM 235, source
`GSM235/tex/GRS-Chap-1.tex`, theorem labelled
`Theorem Shi's local higher covariant derivative estimate`, curvature hypothesis
`eq:In Shi Rm leq K assume`, and its following remark allowing terminal-metric
balls. The standard center estimate on arbitrary backward cylinders is proved
below from the pinned theorem `shi_curvDerivNorm_terminal_of_terminal_ball`;
its constant is independent of scalar curvature. Scalar time derivatives then
follow from the actual evolution equation and dimensional contractions.
-/

noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

def scalarScaleTimeInterval : RealTimeInterval where
  carrier := Iio 1
  regular := Iio 1
  initial := 0
  initial_mem := by norm_num
  regular_subset := Subset.rfl
  regular_isOpen := isOpen_Iio
  regular_mem_nhds := fun ht => Iio_mem_nhds ht

def scalarScaleSolution {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) :
    SolutionOn (I := I) (M := M) scalarScaleTimeInterval :=
  canonicalSolutionOn g f 1 hn.1 hn.2.1 scalarScaleTimeInterval

omit [NeZero (Module.finrank ℝ E)] in
theorem scalarScaleSolution_isSolution {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f) :
    IsSolutionOn (scalarScaleSolution hn) := by
  apply canonicalSolutionOn_isSolutionOn g f 1 hn.1 hn.2.1
  intro t ht
  rw [mem_canonicalTimeDomain_iff]
  change t < 1 at ht
  linarith

/-- The actual norm of the recursively defined Levi-Civita derivatives of Rm. -/
def scalarScaleRmDerivativeNorm {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f)
    (j : ℕ) (t : ℝ) (x : M) : ℝ :=
  Real.sqrt (nablaKRm04NormSqIntrinsic (scalarScaleSolution hn) j t x)

/-- Terminal-metric backward cylinder, with actual curvature of the solution. -/
def BackwardCurvatureCylinder {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M) (r : ℝ) : Prop :=
  0 < r ∧ Icc (t-r^2) t ⊆ D.regular ∧
    ∀ s ∈ Icc (t-r^2) t, ∀ y ∈ riemannianBallOf (S.base.metric t) x r,
      Real.sqrt (nablaKRm04NormSqIntrinsic S 0 s y) ≤ (r⁻¹)^2

/-- Standard local Shi center estimate at all positive derivative orders.
Uniform constants depend on the dimension and derivative order, not the pole,
radius, scalar curvature, or chosen solution. -/
def StandardLocalShiStatement (A : ℕ → ℝ) : Prop :=
  (∀ j, 0 ≤ A j) ∧ ∀ {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
    ∀ (t : ℝ) (x : M) (r : ℝ), t ∈ D.regular →
    RiemannianMetricComplete (S.base.metric t) →
    BackwardCurvatureCylinder S t x r → ∀ j : ℕ, 1 ≤ j →
      Real.sqrt (nablaKRm04NormSqIntrinsic S j t x) ≤ A j / r^(2+j)

/-- The standard cylinder constant is supplied by the pinned local Shi theorem. -/
def scalarScaleShiConstant (j : ℕ) : ℝ :=
  shiLocalUniformBound (Module.finrank ℝ E) j 1
    (1 / (8 * Real.exp ((Module.finrank ℝ E : ℝ)^2)))

omit [T2Space (TangentBundle I M)] [ConnectedSpace M] in
theorem standardLocalShi_proved :
    StandardLocalShiStatement (I := I) (M := M) (scalarScaleShiConstant (E := E)) := by
  refine ⟨fun j => shiLocalUniformBound_nonneg _ _ _ _, ?_⟩
  intro D S hS t x r _ hcomplete hcyl j _
  have hr := hcyl.1
  have hK : 0 < (r⁻¹)^2 := sq_pos_of_pos (inv_pos.mpr hr)
  have hcurv : ∀ s ∈ Icc (t-r^2) t,
      ∀ y ∈ riemannianClosedBallOf (S.base.metric t) x (r/2),
        DifferentialGeometry.CheegerGromovCompactness.curvDerivNormSq 0 (S.base.metric s) y ≤
          ((r⁻¹)^2)^2 := by
    intro s hs y hy
    have hy' : y ∈ riemannianBallOf (S.base.metric t) x r :=
      lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith))
    have hh := hcyl.2.2 s hs y hy'
    rw [DifferentialGeometry.CheegerGromovCompactness.curvNormSq_eq S 0 s y]
    exact (Real.sqrt_le_iff).mp hh |>.2
  have hcpt : IsCompact (riemannianClosedBallOf (S.base.metric t) x (r/2)) :=
    RiemannianMetricComplete.closedEBall_isCompact hcomplete x (r/2)
  have hh := shi_curvDerivNorm_terminal_of_terminal_ball S hS
    (a := t-r^2) (b := t) (by nlinarith [sq_pos_of_pos hr]) hK
    (show 0 < r/2 by linarith) (hcyl.2.1.trans D.regular_subset)
    (fun s hs => hcyl.2.1 ⟨hs.1, hs.2.le⟩) x hcpt hcurv j
  change Real.sqrt (DifferentialGeometry.CheegerGromovCompactness.curvDerivNormSq
    j (S.base.metric t) x) ≤ _ at hh
  rw [DifferentialGeometry.CheegerGromovCompactness.curvNormSq_eq S j t x] at hh
  have hdt : t-(t-r^2) = r^2 := by ring
  have hKt : (r⁻¹)^2 * r^2 = 1 := by field_simp
  have hsqrtK : Real.sqrt ((r⁻¹)^2) = r⁻¹ := Real.sqrt_sq (inv_pos.mpr hr).le
  have hsqrtr : Real.sqrt (r^2) = r := Real.sqrt_sq hr.le
  rw [hdt, hKt, hsqrtK, hsqrtr] at hh
  rw [mul_assoc ((Module.finrank ℝ E : ℝ)^2), hKt] at hh
  have hR : r/2*r⁻¹/(4*Real.exp ((Module.finrank ℝ E : ℝ)^2*1)) =
      1/(8*Real.exp ((Module.finrank ℝ E : ℝ)^2)) := by
    field_simp; ring
  rw [hR] at hh
  convert hh using 1
  dsimp only [scalarScaleShiConstant]
  rw [pow_add]
  field_simp

omit [T2Space (TangentBundle I M)] [ConnectedSpace M] in
theorem exists_standardLocalShi : ∃ A : ℕ → ℝ,
    StandardLocalShiStatement (I := I) (M := M) A :=
  ⟨scalarScaleShiConstant (E := E), standardLocalShi_proved⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem scalarScaleRmDerivativeNorm_zero {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f) (t : ℝ) (x : M) :
    scalarScaleRmDerivativeNorm hn 0 t x =
      Real.sqrt (Tensor0SBundle.normSq0S (scalarCanonicalMetric hn t) x 4
        (metricRm04 (scalarCanonicalMetric hn t) x)) := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem backwardCylinder_of_admissibleAt {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f)
    {t : ℝ} (ht : t < 1) (x : M) {r : ℝ}
    (hcyl : AdmissibleCurvatureCylinderAt hn t x r) :
    BackwardCurvatureCylinder (scalarScaleSolution hn) t x r := by
  refine ⟨hcyl.1, ?_, ?_⟩
  · intro s hs
    exact hs.2.trans_lt ht
  · intro s hs y hy
    exact hcyl.2 s hs.1 (hs.2.trans (le_add_of_nonneg_right (sq_nonneg r))) (hs.2.trans_lt ht) y hy

omit [NeZero (Module.finrank ℝ E)] in
theorem allOrders_of_backwardCylinder {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f)
    (A : ℕ → ℝ) (hShi : StandardLocalShiStatement (I := I) (M := M) A)
    {t : ℝ} (ht : t < 1) (x : M) {r : ℝ}
    (hcyl : BackwardCurvatureCylinder (scalarScaleSolution hn) t x r) (j : ℕ) :
    scalarScaleRmDerivativeNorm hn j t x ≤ max 1 (A j) / r^(2+j) := by
  by_cases hj : j = 0
  · subst j
    have hx : x ∈ riemannianBallOf ((scalarScaleSolution hn).base.metric t) x r := by
      change riemannianEDistOf _ x x < ENNReal.ofReal r
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr hcyl.1
    have h := hcyl.2.2 t ⟨by nlinarith [sq_nonneg r], le_rfl⟩ x hx
    change scalarScaleRmDerivativeNorm hn 0 t x ≤ _ at h
    calc
      scalarScaleRmDerivativeNorm hn 0 t x ≤ (r⁻¹)^2 := h
      _ = 1 / r^(2+0) := by simp [div_eq_mul_inv]
      _ ≤ max 1 (A 0) / r^(2+0) :=
        div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg hcyl.1.le _)
  · have htd : t ∈ canonicalTimeDomain 1 := by
      rw [mem_canonicalTimeDomain_iff]; linarith
    have hcomplete : RiemannianMetricComplete ((scalarScaleSolution hn).base.metric t) :=
      canonicalMetricFamily_complete g f 1 hn.1 hn.2.1 htd
    exact (hShi.2 (scalarScaleSolution hn) (scalarScaleSolution_isSolution hn) t x r ht
      hcomplete hcyl j (Nat.one_le_iff_ne_zero.mpr hj)).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hcyl.1.le _))

/-- Exact scale conversion, including odd derivative orders. -/
theorem inverse_scalar_radius_power (Q c : ℝ) (hQ : 0 < Q) (_hc : 0 < c) (j : ℕ) :
    (c / Real.sqrt Q)^(2+j) = c^(2+j) / Q^((1 : ℝ) + (j : ℝ)/2) := by
  rw [div_pow]
  congr 1
  rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul hQ.le]
  congr 1
  push_cast
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem allOrders_at_scalarScale {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f)
    (A : ℕ → ℝ) (hShi : StandardLocalShiStatement (I := I) (M := M) A)
    {t : ℝ} (ht : t < 1) (x : M) {c : ℝ} (hc : 0 < c)
    (hQ : 0 < scalarCanonicalScalar hn t x)
    (hcyl : BackwardCurvatureCylinder (scalarScaleSolution hn) t x
      (c / Real.sqrt (scalarCanonicalScalar hn t x))) (j : ℕ) :
    scalarScaleRmDerivativeNorm hn j t x ≤
      (max 1 (A j) / c^(2+j)) *
        (scalarCanonicalScalar hn t x)^((1 : ℝ) + (j : ℝ)/2) := by
  have h := allOrders_of_backwardCylinder hn A hShi ht x hcyl j
  rw [inverse_scalar_radius_power _ _ hQ hc j] at h
  convert h using 1; field_simp

omit [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M] in
/-- Scalar evolution and dimensional contractions, with no external time
derivative estimate: orders zero and two of Rm suffice. -/
theorem scalarTimeDerivative_le_curvatureNorms
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {t : ℝ} (ht : t ∈ D.regular) (x : M) :
    |deriv (fun s => S.scalar s x) t| ≤
      (Module.finrank ℝ E : ℝ)^6 * Real.sqrt (nablaKRm04NormSqIntrinsic S 2 t x) +
      2 * (Module.finrank ℝ E : ℝ)^4 *
        (Real.sqrt (nablaKRm04NormSqIntrinsic S 0 t x))^2 := by
  have hlap := Perelman.CanonicalNeighborhood.abs_laplacian_scalar_le_second_curvature S t x
  have hric := ricTower_normSq_le (I := I) S t 0 x
  have hric0 : 0 ≤ Tensor0SBundle.normSq0S (S.family.metric t) x 2 (S.ricci t x) :=
    Tensor0SBundle.normSq0S_nonneg _ _ _ _
  have hRm0 : 0 ≤ nablaKRm04NormSqIntrinsic S 0 t x :=
    Tensor0SBundle.normSq0S_nonneg _ _ _ _
  have hevol := scalar_curvature_evolution S hS ⟨t, ht⟩ x
  rw [(hevol.hasDerivAt (D.regular_mem_nhds ht)).deriv]
  have hric' : Tensor0SBundle.normSq0S (S.family.metric t) x 2 (S.ricci t x) ≤
      (Module.finrank ℝ E : ℝ)^4 * nablaKRm04NormSqIntrinsic S 0 t x := hric
  rw [Real.sq_sqrt hRm0]
  calc
    |laplacianAt (flowG S) t (S.scalar t) x +
        2 * Tensor0SBundle.normSq0S (S.family.metric t) x 2 (S.ricci t x)|
        ≤ |laplacianAt (flowG S) t (S.scalar t) x| +
          |2 * Tensor0SBundle.normSq0S (S.family.metric t) x 2 (S.ricci t x)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (show 0 ≤ 2 * Tensor0SBundle.normSq0S
        (S.family.metric t) x 2 (S.ricci t x) by linarith)]
      linarith

/-- A single explicit constant controls the scalar time derivative at every
pole for which the scalar-scale cylinder is available. -/
theorem scalarTimeDerivative_at_scalarScale {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f)
    (A : ℕ → ℝ) (hShi : StandardLocalShiStatement (I := I) (M := M) A)
    {t : ℝ} (ht : t < 1) (x : M) {c : ℝ} (hc : 0 < c)
    (hQ : 0 < scalarCanonicalScalar hn t x)
    (hcyl : BackwardCurvatureCylinder (scalarScaleSolution hn) t x
      (c / Real.sqrt (scalarCanonicalScalar hn t x))) :
    |deriv (fun s => scalarCanonicalScalar hn s x) t| ≤
      ((Module.finrank ℝ E : ℝ)^6 * (max 1 (A 2) / c^4) +
        2 * (Module.finrank ℝ E : ℝ)^4 * (max 1 (A 0) / c^2)^2) *
        (scalarCanonicalScalar hn t x)^2 := by
  have hb := scalarTimeDerivative_le_curvatureNorms (scalarScaleSolution hn)
    (scalarScaleSolution_isSolution hn) ht x
  have h0 := allOrders_at_scalarScale hn A hShi ht x hc hQ hcyl 0
  have h2 := allOrders_at_scalarScale hn A hShi ht x hc hQ hcyl 2
  norm_num at h0 h2
  have hn0 : 0 ≤ scalarScaleRmDerivativeNorm hn 0 t x := Real.sqrt_nonneg _
  have hn2 : 0 ≤ scalarScaleRmDerivativeNorm hn 2 t x := Real.sqrt_nonneg _
  have hsq : (scalarScaleRmDerivativeNorm hn 0 t x)^2 ≤
      ((max 1 (A 0) / c^2) * scalarCanonicalScalar hn t x)^2 :=
    (sq_le_sq₀ hn0 (hn0.trans h0)).2 h0
  change |deriv (fun s => scalarCanonicalScalar hn s x) t| ≤
    (Module.finrank ℝ E : ℝ)^6 * scalarScaleRmDerivativeNorm hn 2 t x +
      2 * (Module.finrank ℝ E : ℝ)^4 * (scalarScaleRmDerivativeNorm hn 0 t x)^2 at hb
  calc
    _ ≤ _ := hb
    _ ≤ _ := by
      have hh2 := mul_le_mul_of_nonneg_left h2
        (show 0 ≤ (Module.finrank ℝ E : ℝ)^6 by positivity)
      have hh0 := mul_le_mul_of_nonneg_left hsq
        (show 0 ≤ 2 * (Module.finrank ℝ E : ℝ)^4 by positivity)
      nlinarith

omit [NeZero (Module.finrank ℝ E)] in
theorem allOrders_of_admissibleAt_scalarScale {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f)
    (A : ℕ → ℝ) (hShi : StandardLocalShiStatement (I := I) (M := M) A)
    {t : ℝ} (ht : t < 1) (x : M) {c : ℝ} (hc : 0 < c)
    (hQ : 0 < scalarCanonicalScalar hn t x)
    (hcyl : AdmissibleCurvatureCylinderAt hn t x
      (c / Real.sqrt (scalarCanonicalScalar hn t x))) (j : ℕ) :
    scalarScaleRmDerivativeNorm hn j t x ≤
      (max 1 (A j) / c^(2+j)) *
        (scalarCanonicalScalar hn t x)^((1 : ℝ) + (j : ℝ)/2) :=
  allOrders_at_scalarScale hn A hShi ht x hc hQ
    (backwardCylinder_of_admissibleAt hn ht x hcyl) j

theorem scalarTimeDerivative_of_admissibleAt_scalarScale {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f)
    (A : ℕ → ℝ) (hShi : StandardLocalShiStatement (I := I) (M := M) A)
    {t : ℝ} (ht : t < 1) (x : M) {c : ℝ} (hc : 0 < c)
    (hQ : 0 < scalarCanonicalScalar hn t x)
    (hcyl : AdmissibleCurvatureCylinderAt hn t x
      (c / Real.sqrt (scalarCanonicalScalar hn t x))) :
    |deriv (fun s => scalarCanonicalScalar hn s x) t| ≤
      ((Module.finrank ℝ E : ℝ)^6 * (max 1 (A 2) / c^4) +
        2 * (Module.finrank ℝ E : ℝ)^4 * (max 1 (A 0) / c^2)^2) *
        (scalarCanonicalScalar hn t x)^2 :=
  scalarTimeDerivative_at_scalarScale hn A hShi ht x hc hQ
    (backwardCylinder_of_admissibleAt hn ht x hcyl)

end RicciFlow.VolumeDichotomy
