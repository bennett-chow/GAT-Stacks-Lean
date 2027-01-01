/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.HarmonicCentering
import CheegerColdingNaber.Geometry.Metric.HessianIntegrability
import CheegerColdingNaber.Geometry.Comparison.HarmonicDistanceSharp

/-! Centering preserves the actual local gradient, Hessian and Laplacian. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem contMDiffOn_centered_derivatives
    (g : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U)
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U) (c : ℝ) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => u x - c) U ∧
      ∀ x ∈ U, gradFun g (fun y => u y - c) x = gradFun g u x ∧
        hessTensorAt g (fun y => u y - c) x = hessTensorAt g u x ∧
        laplacian (LeviCivita g) g (fun y => u y - c) x =
          laplacian (LeviCivita g) g u x := by
  obtain ⟨hsmooth, he⟩ := contMDiffOn_centered_energy_laplacian g hU hu c
  refine ⟨hsmooth, ?_⟩
  intro x hx
  have hgrad : gradFun g (fun y => u y - c) x = gradFun g u x := by
    rw [Geometry.Connection.gradFun_sub g
      ((hu.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      (mdifferentiableAt_const (c := c)), Geometry.Connection.gradFun_const, sub_zero]
  refine ⟨hgrad, ?_, (he x hx).2⟩
  have hfun : (fun y => u y - c) = fun y => -c + u y := by
    funext y
    ring
  rw [hfun]
  ext v
  have hv : v = Geometry.Curvature.vec2 (I := I) (v 0) (v 1) := by
    funext a
    fin_cases a <;> rfl
  rw [hv, hessTensorAt_apply, hessTensorAt_apply,
    Geometry.Connection.hessFun_add_const g (-c) hU hu hx]
end DifferentialGeometry

/-! Centered actual harmonic approximation to two opposite distance functions. -/
noncomputable section
universe uE uH uM
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Analysis Analysis.Parabolic.TensorSpectral Analysis.Parabolic.Moser Integral.Measure
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Tensor0SBundle
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

/-- A centered actual harmonic function approximates both opposite normalized
distances and retains interior Hessian and near-unit gradient control. -/
theorem exists_centered_opposite_harmonic_approximation_constants
    (n : ℕ) (hn2 : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ L : ℝ, 0 < L ∧
      ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E], Module.finrank ℝ E = n →
      ∀ (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
        (g : SmoothRiemannianMetric I M), RiemannianMetricComplete g →
      ∀ (o p₁ p₂ : M) (R : ℝ), 0 < R →
        let f := fun y => (riemannianEDistOf g p₁ y).toReal - (riemannianEDistOf g p₁ o).toReal
        let e := fun y => (riemannianEDistOf g p₁ y).toReal +
          (riemannianEDistOf g p₂ y).toReal - (riemannianEDistOf g p₁ p₂).toReal
        ricciBoundedBelowOn g (riemannianBallOf g o (2 * L * R))
          ((((n - 1 : ℕ) : ℝ) * (-τ)) / R ^ 2) →
        L * R ≤ (riemannianEDistOf g o p₁).toReal →
        L * R ≤ (riemannianEDistOf g o p₂).toReal → e o ≤ τ * R →
        ∃ h : M → ℝ, h o = 0 ∧
          ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h (riemannianBallOf g o R) ∧
          (∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g h x = 0) ∧
          (∀ x ∈ riemannianBallOf g o R, |h x - f x| ≤ ε * R) ∧
          (∀ x ∈ riemannianBallOf g o R,
            |-h x - ((riemannianEDistOf g p₂ x).toReal -
              (riemannianEDistOf g p₂ o).toReal)| ≤ ε * R) ∧
          IntegrableOn (fun x => normSq0S g x 2 (hessTensorAt g h x))
            (riemannianClosedBallOf g o (R / 2)) (riemannianVolumeMeasure I M g) ∧
          R ^ 2 * (∫ x in riemannianClosedBallOf g o (R / 2),
            normSq0S g x 2 (hessTensorAt g h x) ∂riemannianVolumeMeasure I M g) /
              (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (R / 2)) ≤ ε ∧
          (∀ x ∈ riemannianBallOf g o (R / 4), normGradSqFun g h x ≤ 1 + ε) := by
  let ξ := ε / 4
  have hξ : 0 < ξ := by dsimp only [ξ]; positivity
  have hξε : ξ ≤ ε := by dsimp only [ξ]; linarith
  obtain ⟨τh, hτh, Lh, hLh, hgood⟩ :=
    exists_harmonic_distance_sharp_approximation_constants.{uE, uH, uM} n hn2 hξ
  obtain ⟨τe, hτe, Le, hLe, hexcess⟩ :=
    exists_triangle_excess_constants_of_local_ricci.{uE, uH, uM} n hξ
  let τ := min τh τe
  let L := max Lh Le
  have hτ : 0 < τ := lt_min hτh hτe
  have hL : 0 < L := lt_of_lt_of_le hLh (le_max_left _ _)
  refine ⟨τ, hτ, L, hL, ?_⟩
  intro E _ _ _ hn H _ I _ M _ _ _ _ _ _ g hg o p₁ p₂ R hR f e hRic hfar₁ hfar₂ hbase
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let μ := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g o R
  let A := riemannianClosedBallOf g o (R / 2)
  let m : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hRicAt {a B : ℝ} (ha : τ ≤ a) (hB : B ≤ L) :
      ricciBoundedBelowOn g (riemannianBallOf g o (2 * B * R)) (m * (-a) / R ^ 2) := by
    apply ricciBoundedBelowOn_mono_bound (b := m * (-τ) / R ^ 2)
    · apply div_le_div_of_nonneg_right _ (sq_nonneg R)
      exact mul_le_mul_of_nonneg_left (neg_le_neg ha) hm
    · apply ricciBoundedBelowOn_mono _ hRic
      exact riemannianBallOf_mono g o (by nlinarith)
  have hfarAt (p : M) (hp : L * R ≤ (riemannianEDistOf g o p).toReal)
      {B : ℝ} (hB : B ≤ L) : B * R ≤ (riemannianEDistOf g o p).toReal :=
    (mul_le_mul_of_nonneg_right hB hR.le).trans hp
  have hbaseAt {a : ℝ} (ha : τ ≤ a) : e o ≤ a * R :=
    hbase.trans (mul_le_mul_of_nonneg_right ha hR.le)
  obtain ⟨_, _, _, _, b, _, _, _, _, _, hb, _, hbΔ, herr, _, _, hHi, hH, hgrad⟩ :=
    hgood E hn H I M g hg o p₁ p₂ R hR
      (hRicAt (min_le_left _ _) (le_max_left _ _))
      (hfarAt p₁ hfar₁ (le_max_left _ _)) (hfarAt p₂ hfar₂ (le_max_left _ _))
      (hbaseAt (min_le_left _ _))
  have hE := hexcess E hn H I M g hg o p₁ p₂ R hR
    (hRicAt (min_le_right _ _) (le_max_right _ _))
    (hfarAt p₁ hfar₁ (le_max_right _ _)) (hfarAt p₂ hfar₂ (le_max_right _ _))
    (hbaseAt (min_le_right _ _))
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have ho : o ∈ U := by
    change riemannianEDistOf g o o < ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hR
  have hclosed (x : M) (hx : x ∈ U) : x ∈ riemannianClosedBallOf g o R :=
    (show riemannianEDistOf g o x < ENNReal.ofReal R from hx).le
  have hnonneg (x : M) : 0 ≤ e x := by
    have hh := dist_triangle p₁ x p₂
    rw [dist_comm x p₂] at hh
    change 0 ≤ dist p₁ x + dist p₂ x - dist p₁ p₂
    linarith
  have hbo : |b o| ≤ ξ * R := by simpa only [sub_self, sub_zero] using herr o ho
  let h : M → ℝ := fun x => b x - b o
  obtain ⟨hh, hd⟩ := contMDiffOn_centered_derivatives g hU hb (b o)
  have hplus (x : M) (hx : x ∈ U) : |h x - f x| ≤ 2 * ξ * R := by
    have hbx0 : |b x - f x| ≤ ξ * R := herr x hx
    have hbx := abs_le.mp hbx0
    have hbo' := abs_le.mp hbo
    apply abs_le.mpr
    change -(2 * ξ * R) ≤ b x - b o - f x ∧ b x - b o - f x ≤ 2 * ξ * R
    constructor <;> linarith
  have hminus (x : M) (hx : x ∈ U) :
      |-h x - ((riemannianEDistOf g p₂ x).toReal -
        (riemannianEDistOf g p₂ o).toReal)| ≤ ε * R := by
    have hp := abs_le.mp (hplus x hx)
    have hex := hE x (hclosed x hx)
    have heo := hE o (hclosed o ho)
    change e x ≤ ξ * R at hex
    change e o ≤ ξ * R at heo
    have hx0 := hnonneg x
    have ho0 := hnonneg o
    have hid : f x + ((riemannianEDistOf g p₂ x).toReal -
        (riemannianEDistOf g p₂ o).toReal) = e x - e o := by
      dsimp only [f, e]
      ring
    apply abs_le.mpr
    dsimp only [ξ] at hp hex heo
    constructor <;> linarith
  have hAU : A ⊆ U := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith))
  have hAm : MeasurableSet A := (hg.closedEBall_isCompact o _).isClosed.measurableSet
  have hHeq (x : M) (hx : x ∈ A) :
      normSq0S g x 2 (hessTensorAt g h x) = normSq0S g x 2 (hessTensorAt g b x) := by
    rw [(hd x (hAU hx)).2.1]
  have hHintegral : (∫ x in A, normSq0S g x 2 (hessTensorAt g h x) ∂μ) =
      ∫ x in A, normSq0S g x 2 (hessTensorAt g b x) ∂μ :=
    setIntegral_congr_fun hAm hHeq
  refine ⟨h, sub_self _, hh, ?_, ?_, hminus,
    hHi.congr_fun (fun x hx => (hHeq x hx).symm) hAm, ?_, ?_⟩
  · intro x hx
    rw [(hd x hx).2.2]
    exact hbΔ x hx
  · intro x hx
    exact (hplus x hx).trans (by dsimp only [ξ]; nlinarith)
  · change R ^ 2 * (∫ x in A, normSq0S g x 2 (hessTensorAt g h x) ∂μ) / _ ≤ ε
    rw [hHintegral]
    exact hH.trans hξε
  · intro x hx
    have hxU := riemannianBallOf_mono g o (show R / 4 ≤ R by linarith) hx
    rw [normGradSqFun_def, (hd x hxU).1]
    exact (hgrad x hx).trans (add_le_add (le_refl 1) hξε)
end DifferentialGeometry
