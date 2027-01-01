import IndexTheory.Geometry.CollarAdjCommutatorD2Kernel
import IndexTheory.Geometry.CollarColumnTimeDerivMinus
import IndexTheory.Geometry.CollarOrientationFlip

/-! # The actual Whitney column of the adjoint squared residual profile -/
noncomputable section
open Set Filter Topology Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff BigOperators
namespace IndexTheory

namespace Collar

section CommD2ColumnValue

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M) (o : ManifoldOrientation 𝓘(ℝ, EM) M 4)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [FiniteDimensional ℝ EM]
  [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M] in
private theorem cylPoint_apply_of_source {p : Y × ℝ} (hp : p ∈ c.source) :
    cylPoint c.symm (c p) = (-p.2, p.1) := by
  unfold cylPoint
  rw [show c.symm (c p) = p from c.toPartialEquiv.left_inv hp]

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [FiniteDimensional ℝ EM]
  [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M] in
private theorem cylPoint_of_inverse_eq {x' : M} {y' : Y} {u' : ℝ} (hx' : c.symm x' = (y', -u')) :
    cylPoint c.symm x' = (u', y') := by
  unfold cylPoint
  rw [hx', neg_neg]

/-- **Whitney value of the pushed `D²`-commutator column**: on `K`,
`ι(push W^{D²}_t)(x) = 1_{c.target}(x) · K̃^{D²}_t(x, x′) b`. -/
theorem formVec4_cylAdjCommutatorD2Column {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) {R ε : ℝ}
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) {B : ℝ} (hB : ∀ j ∈ Finset.Icc 1 4, ∀ x, |deriv^[j] ψ x| ≤ B)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {y' : Y} {u' : ℝ}
    (hu' : 0 ≤ u') {x' : M} (hx' : c.symm x' = (y', -u')) (b : Whitney.FormFibre4 WM.n)
    {x : M} (hxK : x ∈ K) :
    formVec4 WM (neckPushT c
        (modeSeriesPlus h oY.opposite (modeData_commD2EvenAdj WY h oY hψ ht u' y'
            (extrEven WY WM c (y', -u') b)) +
          modeSeriesPlus h oY.opposite (modeData_commD2OddAdj WY h oY hψ ht u' y'
            (extrOdd WY WM c (y', -u') b)))) x =
      neckWeight c (fun _ => 1) x • cylAdjCommutatorD2Kernel4 WY WM h oY c c.symm ψ t x x' b := by
  classical
  obtain ⟨K₁, N, hK₁, hU⟩ := exists_adjCommutatorD2_uniform_bound h oY hψ hB
  obtain ⟨Mb, hMb, -, hMb0, hdom⟩ := hU t ht ht1
  have hdom' : ∀ i s y, s ≤ 0 → |adjCommutatorD2 ψ (evenSigEigenvalue h oY i) u' t s| *
      Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y') ≤ Mb i := by
    intro i s y hs
    have := hdom i u' s y y' (by linarith) hu'
    refine this.trans ?_
    have hE : Real.exp (-(-s - u') ^ 2 / (8 * t)) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (-s - u')]) (by positivity))
    exact mul_le_of_le_one_right (hMb0 i) hE
  have hsE : ∀ s y, s ≤ 0 → Summable fun i =>
      WY.modeKernelTerm h (adjCommutatorD2 ψ (evenSigEigenvalue h oY i) u' t s)
        (evenSigForm h oY i) y y' := fun s y hs =>
    summable_evenModeKernelTerm WY h oY hMb fun i => hdom' i s y hs
  have hsO : ∀ s y, s ≤ 0 → Summable fun i =>
      WY.oddModeKernelTerm h (adjCommutatorD2 ψ (evenSigEigenvalue h oY i) u' t s)
        (evenOddStar h oY (evenSigForm h oY i)) y y' := fun s y hs =>
    summable_oddModeKernelTerm WY h oY hMb fun i => hdom' i s y hs
  refine formVec4_modeColumnOpp_gen WY WM h oY oY.opposite g o.opposite c hc.opposite hwS hwV hKs (extrEven WY WM c (y', -u') b)
    (extrOdd WY WM c (y', -u') b)
    (P := fun i s => adjCommutatorD2 ψ (evenSigEigenvalue h oY i) u' t s)
    (fun i s hs => adjCommutatorD2_eq_zero_off hψ0 hψε _ u' t hs) (fun _ => 1)
    (fun i s => adjCommutatorD2 ψ (evenSigEigenvalue h oY i) u' t s) (fun _ _ _ _ _ => (one_mul _).symm)
    hsE hsO
    (fun x => neckWeight c (fun _ => 1) x • cylAdjCommutatorD2Kernel4 WY WM h oY c c.symm ψ t x x' b)
    (fun y s hp _ _ _ => ?_) (fun x hx => ?_)
    (modeData_commD2EvenAdj WY h oY hψ ht u' y' (extrEven WY WM c (y', -u') b))
    (modeData_commD2OddAdj WY h oY hψ ht u' y' (extrOdd WY WM c (y', -u') b)) hxK
  · rw [neckWeight_apply_of_mem c _ hp, one_smul, one_smul]
    unfold cylAdjCommutatorD2Kernel4 cylAdjCommutatorD2Block embMinus
    rw [cylPoint_apply_of_source c hp, cylPoint_of_inverse_eq c hx', hx']
    simp only [Whitney.Data.modeKernelSeries, Whitney.Data.oddModeKernelSeries, neg_neg]
    rfl
  · by_cases hxt : x ∈ c.target
    · have hs := hx.resolve_left (not_not.mpr hxt)
      have hO : IsOpen {u : ℝ | R / 2 < u ∨ u < -ε} :=
        (isOpen_lt continuous_const continuous_id).union (isOpen_lt continuous_id continuous_const)
      have hz : ∀ u ∈ {u : ℝ | R / 2 < u ∨ u < -ε}, ψ u = 0 := fun u hu =>
        hu.elim (hψ0 u) (hψε u)
      have hd : ∀ j : ℕ, ∀ u ∈ {u : ℝ | R / 2 < u ∨ u < -ε}, deriv^[j] ψ u = 0 := by
        intro j
        induction j with
        | zero => exact hz
        | succ j ih =>
          intro u hu
          rw [Function.iterate_succ_apply']
          exact deriv_eq_zero_of_eqOn_zero hO ih hu
      have hq : ∀ j ∈ Finset.Icc 1 4, deriv^[j] ψ (cylPoint c.symm x).1 = 0 := fun j _ =>
        hd j _ (by
          show R / 2 < -(c.symm x).2 ∨ -(c.symm x).2 < -ε
          rcases hs with hs | hs
          · left; linarith
          · right; linarith)
      unfold cylAdjCommutatorD2Kernel4
      rw [cylAdjCommutatorD2Block_eq_zero WY h oY hψ ht hq]
      simp
    · simp only [neckWeight, hxt, ↓reduceIte, zero_smul]

end CommD2ColumnValue

end Collar

end IndexTheory
