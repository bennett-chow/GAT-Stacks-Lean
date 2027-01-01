import RicciFlow.CheegerNaber2015.CodimensionTwo.EmbeddedRecovery.Boundary
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.PointwiseChart
import RicciFlow.CheegerNaber2015.Splitting.Centering

/-! A single harmonic inverse chart on the unit ball from the complete inner comparison disk. -/
noncomputable section
open Set Metric Manifold Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Tensor0SBundle
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ}
private theorem shifted_jets {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 n) M) {U : Set M} (hU : IsOpen U) {u : M → ℝ}
    (hs : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ u U) (c : ℝ) {x : M} (hx : x ∈ U) :
    gradFun g (fun y => u y - c) x = gradFun g u x ∧
      hessTensorAt g (fun y => u y - c) x = hessTensorAt g u x ∧
      laplacian (LeviCivita g) g (fun y => u y - c) x = laplacian (LeviCivita g) g u x := by
  have hh : hessTensorAt g (fun y => u y - c) x = hessTensorAt g u x := by
    rw [show (fun y => u y - c) = fun y => -c + u y from funext fun _ => sub_eq_neg_add ..]
    ext v
    change hessFun g (fun y => -c + u y) x (v 0) (v 1) = hessFun g u x (v 0) (v 1)
    rw [Geometry.Connection.hessFun_add_const g (-c) hU hs hx]
  refine ⟨?_,hh,?_⟩
  · rw [Geometry.Connection.gradFun_sub g
      ((hs.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      (mdifferentiableAt_const (c := c)), Geometry.Connection.gradFun_const, sub_zero]
  · rw [lap_eq_hess_on g hU (hs.sub contMDiffOn_const) hx, hh, ← lap_eq_hess_on g hU hs hx]

universe u
theorem exists_jet_tolerance_for_embedded_unit_chart (n : ℕ) :
    ∃ ε > (0 : ℝ), ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (p : M)
    (Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (Euc n) M ∞) (w : Fin n → M → ℝ),
    ball 0 (4 / 3 : ℝ) ⊆ Φ.source → (∀ j, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (w j) (Φ '' ball 0 (4/3))) →
    (∀ j, ∀ z ∈ closedBall 0 (129/100 : ℝ), laplacian (LeviCivita g) g (w j) (Φ z) = 0) →
    (∀ z ∈ closedBall 0 (11 / 10 : ℝ),
      ‖HorizontalLift.gram g w (Φ z) - HorizontalLift.identity n‖ < ε ∧
      HorizontalLift.hessianSum g w (Φ z) < ε ∧ ∀ j, Real.sqrt (normGradSqFun g (w j) (Φ z)) ≤ 2) →
    (let K := Φ '' closedBall 0 (11/10 : ℝ)
     p ∈ K ∧ ∀ x ∈ K, euclideanTuple (fun j y => w j y - w j p) x ∈ ball 0 1 → x ∈ interior K) →
    HasEllipticChart g (1 / 2) 2 p 1 := by
  obtain ⟨ε,hε,H⟩ := exists_tolerance_for_harmonic_inverse_chart.{u} n (by norm_num : (0:ℝ) < 1)
  refine ⟨ε,hε, fun {M} _ _ _ _ _ g p Φ w hsrc hsm hh hjet hbd => ?_⟩
  let K := Φ '' closedBall 0 (11/10 : ℝ)
  let V := Φ '' ball 0 (4/3 : ℝ)
  let f j y := w j y - w j p
  have hKU : K ⊆ V := image_mono (closedBall_subset_ball (by norm_num))
  have hin : interior K ⊆ V := interior_subset.trans hKU
  have hopen : IsOpen V := Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball hsrc
  have hK : IsCompact K := (isCompact_closedBall ..).image_of_continuousOn
    (Φ.contMDiffOn_toFun.continuousOn.mono ((closedBall_subset_ball (by norm_num)).trans hsrc))
  have hfs j : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (f j) V := (hsm j).sub contMDiffOn_const
  have he j (x : M) (hx : x ∈ interior K) := shifted_jets g hopen (hsm j) (w j p) (hin hx)
  apply H g f hK p hbd.1 (fun _ => sub_self _) ((HorizontalLift.contMDiffOn_euclideanTuple hfs)
    |>.continuousOn.mono hKU) hbd.2 (fun j => (hfs j).mono hin)
  · intro j x hx
    obtain ⟨z,hz,hzx⟩ := interior_subset hx
    exact (he j x hx).2.2.trans (hzx ▸ hh j z (closedBall_subset_closedBall (by norm_num) hz))
  · intro x hx j
    obtain ⟨z,hz,hzx⟩ := interior_subset hx
    rw [show gradFun g (f j) x = gradFun g (w j) x from (he j x hx).1, ← hzx]
    exact (hjet z hz).2.2 j
  · intro x hx
    obtain ⟨z,hz,hzx⟩ := interior_subset hx
    have hm : HorizontalLift.gram g f x = HorizontalLift.gram g w x := by
      ext i j
      change g.inner x (gradFun g (f i) x) (gradFun g (f j) x) = _
      rw [(he i x hx).1,(he j x hx).1]
      rfl
    rw [hm,← hzx]
    exact (hjet z hz).1
  · intro x hx
    obtain ⟨z,hz,hzx⟩ := interior_subset hx
    have hF : HorizontalLift.hessianSum g f x = HorizontalLift.hessianSum g w x := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show hessTensorAt g (f j) x = hessTensorAt g (w j) x from (he j x hx).2.1]
    rw [hF,← hzx]
    exact (hjet z hz).2.1

end DifferentialGeometry.HarmonicRadius
