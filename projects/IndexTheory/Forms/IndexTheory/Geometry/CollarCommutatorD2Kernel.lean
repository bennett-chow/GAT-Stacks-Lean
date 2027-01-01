import IndexTheory.Geometry.CollarColumnD2
import IndexTheory.Geometry.APSCylinderUniformBounds
import IndexTheory.Analysis.APSKernelHigherDerivBounds

/-!
# Squared signature columns of the collar cutoff commutator

The actual residual profiles have a summable Gaussian majorant and their transported
Whitney kernels decay uniformly when the two cutoff supports are separated.
Adapted from the existing OSO collar proof drafts; the column consumer is checked here.
-/
noncomputable section
open Set Filter Topology Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff BigOperators
namespace IndexTheory

section UniformCommD2Bound

open SpectralEta

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- **Uniform-in-time mode domination of the `D²`-profiles of the cut-off commutator.** There are
`K, N` such that for every `0 < t ≤ 1` some summable `M` with `Σ_i M_i ≤ K (1/t)^N` dominates
`|(-f″ + λ_i² f)(s)| √(ρ_i(y) ρ_i(y′)) ≤ M_i e^{-(u-v)²/8t}` (`u = -s ≥ 0`, `v ≥ 0`). -/
theorem exists_modeCommutatorD2_uniform_bound (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {B : ℝ}
    (hB : ∀ j ∈ Finset.Icc 1 4, ∀ x, |deriv^[j] ψ x| ≤ B) :
    ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ Mb : evenSigIdx g o → ℝ, Summable Mb ∧ ∑' i, Mb i ≤ K * (1 / t) ^ N ∧
        (∀ i, 0 ≤ Mb i) ∧ ∀ i v s y y', 0 ≤ -s → 0 ≤ v →
          |-deriv (deriv (modeCommutator ψ (evenSigEigenvalue g o i) v t)) s +
              evenSigEigenvalue g o i ^ 2 * modeCommutator ψ (evenSigEigenvalue g o i) v t s| *
              Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y') ≤
            Mb i * Real.exp (-(-s - v) ^ 2 / (8 * t)) := by
  obtain ⟨C, hC0, hCb⟩ := exists_abs_modeCommutator_D2_le hψ hB
  obtain ⟨q, Bρ, hBρ, hρ⟩ := exists_evenModeDensity_le_poly g o
  obtain ⟨-, -, -, ⟨c, hc, hgap⟩, ⟨σ, hσ0, hσ⟩⟩ := evenSigEigenvalue_spec g o
  have hfin : Finite {i // evenSigEigenvalue g o i = 0} :=
    (evenSigEigenvalue_fiber_finite g o 0).to_subtype
  set lam := evenSigEigenvalue g o
  obtain ⟨K, n, hK, hS⟩ := exists_tsum_modePoly_heat_le lam hc hgap hσ0 hσ (q + 4)
  refine ⟨C * Bρ * K, n + 4, by positivity, fun t ht ht1 => ?_⟩
  obtain ⟨hsum, hle⟩ := hS t ht ht1
  refine ⟨fun i => C * Bρ * (1 / t) ^ 4 * ((lam i ^ 2 + 2) ^ (q + 4) * Real.exp (-(lam i ^ 2) * t)),
    hsum.mul_left _, ?_, fun i => by positivity, fun i v s y y' hs hv => ?_⟩
  · rw [tsum_mul_left]
    calc C * Bρ * (1 / t) ^ 4 * ∑' i, (lam i ^ 2 + 2) ^ (q + 4) * Real.exp (-(lam i ^ 2) * t)
        ≤ C * Bρ * (1 / t) ^ 4 * (K * (1 / t) ^ n) := by gcongr
      _ = C * Bρ * K * (1 / t) ^ (n + 4) := by rw [pow_add]; ring
  · have hX : (1 : ℝ) ≤ lam i ^ 2 + 2 := by nlinarith [sq_nonneg (lam i)]
    have hD : Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y') ≤
        Bρ * (lam i ^ 2 + 2) ^ q := by
      have hy := hρ i y
      have hy' := hρ i y'
      have h0 := evenModeDensity_nonneg g o i y
      have h0' := evenModeDensity_nonneg g o i y'
      rw [Real.sqrt_le_left (by positivity)]
      calc evenModeDensity g o i y * evenModeDensity g o i y' ≤
            (Bρ * (lam i ^ 2 + 2) ^ q) * (Bρ * (lam i ^ 2 + 2) ^ q) :=
            mul_le_mul hy hy' h0' (h0.trans hy)
        _ = (Bρ * (lam i ^ 2 + 2) ^ q) ^ 2 := by ring
    have hL : |lam i| + 1 ≤ lam i ^ 2 + 2 := by nlinarith [sq_abs (lam i), abs_nonneg (lam i)]
    have hL4 : (|lam i| + 1) ^ 4 ≤ (lam i ^ 2 + 2) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hL 4
    have hb := hCb t ht ht1 (lam i) v s hs hv
    have hsq0 := Real.sqrt_nonneg (evenModeDensity g o i y * evenModeDensity g o i y')
    have hG := (Real.exp_pos (-(-s - v) ^ 2 / (8 * t))).le
    have he := (Real.exp_pos (-(lam i ^ 2) * t)).le
    calc _ ≤ (C * (|lam i| + 1) ^ 4 * (1 / t) ^ 4 * Real.exp (-(lam i ^ 2) * t) *
            Real.exp (-(-s - v) ^ 2 / (8 * t))) * (Bρ * (lam i ^ 2 + 2) ^ q) :=
          mul_le_mul hb hD hsq0 (by positivity)
      _ ≤ (C * (lam i ^ 2 + 2) ^ 4 * (1 / t) ^ 4 * Real.exp (-(lam i ^ 2) * t) *
            Real.exp (-(-s - v) ^ 2 / (8 * t))) * (Bρ * (lam i ^ 2 + 2) ^ q) := by gcongr
      _ = _ := by beta_reduce; rw [pow_add]; ring

end UniformCommD2Bound


namespace SpectralEta

/-- The `D²`-profile of the cut-off commutator: `-f″ + λ² f` for `f = modeCommutator ψ λ v t`. -/
def modeCommutatorD2 (ψ : ℝ → ℝ) (lam v t s : ℝ) : ℝ :=
  -deriv (deriv (modeCommutator ψ lam v t)) s + lam ^ 2 * modeCommutator ψ lam v t s

theorem contDiff_modeCommutatorD2 {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (lam v t : ℝ) :
    ContDiff ℝ ∞ (modeCommutatorD2 ψ lam v t) := by
  have hf := Collar.contDiff_modeCommutator hψ lam v t
  exact ((hf.iterate_deriv 2 : ContDiff ℝ ∞ (deriv (deriv (modeCommutator ψ lam v t)))).neg).add
    (contDiff_const.mul hf)

/-- Derivative bounds for the `D²`-profiles on compacts. -/
theorem exists_norm_iteratedFDeriv_modeCommutatorD2_le {t : ℝ} (ht : 0 < t) (v : ℝ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (m : ℕ) {L : Set ℝ} (hL : IsCompact L) :
    ∃ K, 0 ≤ K ∧ ∀ lam, ∀ s ∈ L, ‖iteratedFDeriv ℝ m (modeCommutatorD2 ψ lam v t) s‖ ≤
      K * (1 + |lam|) ^ (m + 3 + 1) * Real.exp (-lam ^ 2 * t) := by
  obtain ⟨K2, hK20, hK2⟩ := exists_norm_iteratedFDeriv_modeCommutator_le ht v hψ (m + 2) hL
  obtain ⟨K0, hK00, hK0⟩ := exists_norm_iteratedFDeriv_modeCommutator_le ht v hψ m hL
  refine ⟨K2 + K0, by positivity, fun lam s hs => ?_⟩
  set f := modeCommutator ψ lam v t
  have hf := Collar.contDiff_modeCommutator hψ lam v t
  have hf2 : ContDiff ℝ ∞ (deriv (deriv f)) := hf.iterate_deriv 2
  have hsplit : modeCommutatorD2 ψ lam v t =
      (fun s => (-1 : ℝ) • deriv (deriv f) s) + fun s => (lam ^ 2) • f s := by
    funext s; simp only [modeCommutatorD2, Pi.add_apply, smul_eq_mul, f]; ring
  rw [hsplit, iteratedFDeriv_add_apply ((hf2.const_smul _).contDiffAt.of_le (by exact_mod_cast le_top))
    ((hf.const_smul _).contDiffAt.of_le (by exact_mod_cast le_top)),
    iteratedFDeriv_const_smul_apply' (hf2.contDiffAt.of_le (by exact_mod_cast le_top)),
    iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by exact_mod_cast le_top))]
  have e2 : ‖iteratedFDeriv ℝ m (deriv (deriv f)) s‖ = ‖iteratedFDeriv ℝ (m + 2) f s‖ := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_succ', iteratedDeriv_succ']
  have b2 := hK2 lam s hs
  have b0 := hK0 lam s hs
  have hl : lam ^ 2 ≤ (1 + |lam|) ^ 2 := by nlinarith [sq_abs lam, abs_nonneg lam]
  have he := (Real.exp_pos (-lam ^ 2 * t)).le
  have hp : (1 + |lam|) ^ (m + 1 + 1) * (1 + |lam|) ^ 2 = (1 + |lam|) ^ (m + 3 + 1) := by
    rw [← pow_add]
  have hp2 : m + 2 + 1 + 1 = m + 3 + 1 := by omega
  rw [hp2] at b2
  calc ‖(-1 : ℝ) • iteratedFDeriv ℝ m (deriv (deriv f)) s + lam ^ 2 • iteratedFDeriv ℝ m f s‖
      ≤ ‖iteratedFDeriv ℝ m (deriv (deriv f)) s‖ + lam ^ 2 * ‖iteratedFDeriv ℝ m f s‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, norm_neg, norm_one, one_mul, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg lam)]
    _ ≤ K2 * (1 + |lam|) ^ (m + 3 + 1) * Real.exp (-lam ^ 2 * t) +
          (1 + |lam|) ^ 2 * (K0 * (1 + |lam|) ^ (m + 1 + 1) * Real.exp (-lam ^ 2 * t)) := by
        rw [e2]
        exact add_le_add b2 (mul_le_mul hl b0 (norm_nonneg _) (by positivity))
    _ = (K2 + K0) * (1 + |lam|) ^ (m + 3 + 1) * Real.exp (-lam ^ 2 * t) := by
        rw [← hp]; ring

end SpectralEta

namespace Collar

open SpectralEta ModeSeries

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

theorem coeffRapid_modeCommutatorD2 {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) {c : evenSigIdx h oY → ℝ} {C : ℝ} {q : ℕ} (hC : 0 ≤ C)
    (hc : ∀ i, |c i| ≤ C * (evenSigEigenvalue h oY i ^ 2 + 2) ^ q) :
    CoeffRapid (fun i s => c i * modeCommutatorD2 ψ (evenSigEigenvalue h oY i) u' t s)
      (evenSigEigenvalue h oY) univ :=
  coeffRapid_of_poly 3 (summable_modePoly_heat h oY ht) hC hc fun m L hL => by
    obtain ⟨K, hK0, hK⟩ := exists_norm_iteratedFDeriv_modeCommutatorD2_le ht u' hψ m hL
    exact ⟨K, hK0, fun i s hs => hK _ s hs⟩

/-- Mode data of the even `D²`-commutator column. -/
theorem modeData_commD2Even {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) (y' : Y) (e : Whitney.Data.EvenFibre WY.n) :
    ModeData h (fun i => evenModeTuple (evenSigForm h oY i)) (evenSigEigenvalue h oY)
      (fun i s => WY.pairCovec h (evenSigForm h oY i) y' e *
        modeCommutatorD2 ψ (evenSigEigenvalue h oY i) u' t s) :=
  modeData_evenColumn h oY (fun i => contDiff_modeCommutatorD2 hψ (evenSigEigenvalue h oY i) u' t)
    (fun i => WY.pairCovec h (evenSigForm h oY i) y' e)
    (coeffRapid_modeCommutatorD2 h oY hψ ht u'
      (exists_abs_pairCovec_le_poly WY h oY e).choose_spec.choose_spec.1
      fun i => (exists_abs_pairCovec_le_poly WY h oY e).choose_spec.choose_spec.2 i y')

/-- Mode data of the odd `D²`-commutator column. -/
theorem modeData_commD2Odd {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) (y' : Y) (e' : Whitney.Data.OddFibre WY.n) :
    ModeData h (fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
      (evenSigEigenvalue h oY)
      (fun i s => WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' *
        modeCommutatorD2 ψ (evenSigEigenvalue h oY i) u' t s) :=
  modeData_oddColumn h oY (fun i => contDiff_modeCommutatorD2 hψ (evenSigEigenvalue h oY i) u' t)
    (fun i => WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e')
    (coeffRapid_modeCommutatorD2 h oY hψ ht u'
      (exists_abs_oddPairCovec_le_poly WY h oY e').choose_spec.choose_spec.1
      fun i => (exists_abs_oddPairCovec_le_poly WY h oY e').choose_spec.choose_spec.2 i y')

end Collar


namespace Collar

section CommD2Kernel

open SpectralEta

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

/-- The block cylinder kernel of the `D²`-profiles of the cut-off commutator (even ⊕ odd), with
mode kernels `k_i(u, v) = (-f_i″ + λ_i² f_i)(-u)`. -/
def cylCommutatorD2Block (ψ : ℝ → ℝ) (t : ℝ) (q q' : ℝ × Y) :
    Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n →L[ℝ]
      Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n :=
  (WY.modeKernelSeries h (fun i u v => modeCommutatorD2 ψ (evenSigEigenvalue h oY i) v t (-u))
      (evenSigForm h oY) q q').prodMap
    (WY.oddModeKernelSeries h (fun i u v => modeCommutatorD2 ψ (evenSigEigenvalue h oY i) v t (-u))
      (fun i => evenOddStar h oY (evenSigForm h oY i)) q q')

/-- The transported `D²`-commutator kernel `Emb⁺_x ∘ K^{D²}_t ∘ Extr⁺_{σ x′}`. -/
def cylCommutatorD2Kernel4 (c : Y × ℝ → M) (σ : M → Y × ℝ) (ψ : ℝ → ℝ) (t : ℝ) (x x' : M) :
    Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n :=
  (embPlus WY WM h oY σ x).comp ((cylCommutatorD2Block WY h oY ψ t (cylPoint σ x) (cylPoint σ x')).comp
    ((extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x'))))

/-- The `D²`-profile vanishes where the cut-off derivatives of orders `1..4` vanish. -/
theorem modeCommutatorD2_eq_zero {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (lam v : ℝ) {t : ℝ}
    (ht : 0 < t) {s : ℝ} (h0 : ∀ j ∈ Finset.Icc 1 4, deriv^[j] ψ (-s) = 0) :
    modeCommutatorD2 ψ lam v t s = 0 := by
  unfold modeCommutatorD2
  rw [modeCommutator_D2_eq hψ lam v ht s, h0 1 (by simp), h0 2 (by simp), h0 3 (by simp),
    h0 4 (by simp)]
  ring

/-- The `D²`-block vanishes at cylinder points where the cut-off derivatives vanish. -/
theorem cylCommutatorD2Block_eq_zero {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 < t)
    {q q' : ℝ × Y} (h0 : ∀ j ∈ Finset.Icc 1 4, deriv^[j] ψ q.1 = 0) :
    cylCommutatorD2Block WY h oY ψ t q q' = 0 := by
  have hk : ∀ i, modeCommutatorD2 ψ (evenSigEigenvalue h oY i) q'.1 t (-q.1) = 0 := fun i =>
    modeCommutatorD2_eq_zero hψ _ _ ht (by simpa only [neg_neg] using h0)
  unfold cylCommutatorD2Block Whitney.Data.modeKernelSeries Whitney.Data.oddModeKernelSeries
  simp only [hk, Whitney.Data.modeKernelTerm, Whitney.Data.oddModeKernelTerm, zero_smul,
    ContinuousLinearMap.smulRight_zero, tsum_zero]
  rfl

/-- **Uniform Gaussian bound for the `D²`-block**: `‖K^{D²}_t((u,y),(v,y′))‖ ≤ K (1/t)^N e^{-(u-v)²/8t}`
for `u, v ≥ 0`, `0 < t ≤ 1`. -/
theorem exists_norm_cylCommutatorD2Block_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {B : ℝ}
    (hB : ∀ j ∈ Finset.Icc 1 4, ∀ x, |deriv^[j] ψ x| ≤ B) :
    ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ q q' : ℝ × Y, 0 ≤ q.1 → 0 ≤ q'.1 →
      ‖cylCommutatorD2Block WY h oY ψ t q q'‖ ≤ K * (1 / t) ^ N * Real.exp (-(q.1 - q'.1) ^ 2 / (8 * t)) := by
  obtain ⟨K₁, N, hK₁, hU⟩ := exists_modeCommutatorD2_uniform_bound h oY hψ hB
  obtain ⟨C, hC0, hC⟩ := WY.exists_norm_pairKernel_le h
  obtain ⟨D, hD0, hD⟩ := WY.exists_norm_oddPairKernel_le h
  refine ⟨(C + D) * K₁, N, by positivity, fun t ht ht1 q q' hq hq' => ?_⟩
  obtain ⟨Mb, hMb, hMbs, hMb0, hdom⟩ := hU t ht ht1
  set G : ℝ → ℝ → ℝ := fun u v => Real.exp (-(u - v) ^ 2 / (8 * t))
  have hdE : ∀ i u v y y', 0 ≤ u → 0 ≤ v →
      |modeCommutatorD2 ψ (evenSigEigenvalue h oY i) v t (-u)| *
        √(pairDensity h (evenSigForm h oY i) y * pairDensity h (evenSigForm h oY i) y') ≤
        Mb i * G u v := fun i u v y y' hu hv => by
    have := hdom i v (-u) y y' (by simpa using hu) hv
    simp only [neg_neg] at this
    exact this
  have hdO : ∀ i u v y y', 0 ≤ u → 0 ≤ v →
      |modeCommutatorD2 ψ (evenSigEigenvalue h oY i) v t (-u)| *
        √(oddPairDensity h (evenOddStar h oY (evenSigForm h oY i)) y *
          oddPairDensity h (evenOddStar h oY (evenSigForm h oY i)) y') ≤ Mb i * G u v :=
    fun i u v y y' hu hv => by
      rw [oddPairDensity_evenOddStar, oddPairDensity_evenOddStar]
      exact hdE i u v y y' hu hv
  have hE := WY.norm_modeKernelSeries_le h hC0 (fun φ y y' => by
      have := hC φ y y'; exact this) (G := G) hMb hdE hq hq'
  have hO := WY.norm_oddModeKernelSeries_le h hD0 (fun φ y y' => by
      have := hD φ y y'; exact this) (G := G) hMb hdO hq hq'
  have hG0 : 0 ≤ G q.1 q'.1 := (Real.exp_pos _).le
  unfold cylCommutatorD2Block
  refine (ContinuousLinearMap.norm_prodMap_le' _ _).trans ?_
  calc _ ≤ C * ((∑' i, Mb i) * G q.1 q'.1) + D * ((∑' i, Mb i) * G q.1 q'.1) := add_le_add hE hO
    _ = (C + D) * (∑' i, Mb i) * G q.1 q'.1 := by ring
    _ ≤ (C + D) * (K₁ * (1 / t) ^ N) * G q.1 q'.1 := by gcongr
    _ = _ := by ring

end CommD2Kernel

end Collar


namespace Collar

section CommD2Column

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
/-- All derivatives of a function vanishing on an open set vanish there. -/
private theorem iterate_deriv_eq_zero_of_eqOn_zero {f : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O)
    (hf : ∀ u ∈ O, f u = 0) : ∀ j : ℕ, ∀ u ∈ O, deriv^[j] f u = 0 := by
  intro j
  induction j with
  | zero => exact hf
  | succ j ih =>
    intro u hu
    rw [Function.iterate_succ_apply']
    exact deriv_eq_zero_of_eqOn_zero hO ih hu

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [FiniteDimensional ℝ EM]
  [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M] in
/-- The `D²`-profile vanishes off the window. -/
theorem modeCommutatorD2_eq_zero_off {ψ : ℝ → ℝ} {R ε : ℝ} (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (lam v t : ℝ) {s : ℝ} (hs : s < -R / 2 ∨ ε < s) :
    modeCommutatorD2 ψ lam v t s = 0 := by
  set O : Set ℝ := {s | s < -R / 2 ∨ ε < s}
  have hO : IsOpen O := (isOpen_lt continuous_id continuous_const).union
    (isOpen_lt continuous_const continuous_id)
  have h0 : ∀ u ∈ O, modeCommutator ψ lam v t u = 0 := fun u hu =>
    modeCommutator_eq_zero_off hψ0 hψε lam v t hu
  have h1 : ∀ u ∈ O, deriv (modeCommutator ψ lam v t) u = 0 := fun u hu =>
    deriv_eq_zero_of_eqOn_zero hO h0 hu
  unfold modeCommutatorD2
  rw [deriv_eq_zero_of_eqOn_zero hO h1 hs, h0 s hs]
  ring

omit [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] in
/-- **Exponential decay of the transported `D²`-commutator kernel on `K × K`.** For column points
`x′ = c(y′, -u′)` with `0 ≤ u′ ≤ c₀` in the window, and cut-off derivatives vanishing on
`0 ≤ u < a` with `a − c₀ ≥ δ > 0`: `‖1_T(x) K̃^{D²}_t(x, x′)‖ ≤ D (1/t)^N e^{-δ²/8t}`. -/
theorem exists_norm_cylCommutatorD2Kernel4_le {R ε : ℝ}
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source) {K : Set M} (hK : IsCompact K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) {B : ℝ} (hB : ∀ j ∈ Finset.Icc 1 4, ∀ x, |deriv^[j] ψ x| ≤ B)
    {δ a c₀ : ℝ} (hδ : 0 < δ) (hac : δ ≤ a - c₀)
    (hψa : ∀ u, 0 ≤ u → u < a → ∀ j ∈ Finset.Icc 1 4, deriv^[j] ψ u = 0) :
    ∃ (D : ℝ) (N : ℕ), 0 ≤ D ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x ∈ K, ∀ (x' : M) (y' : Y) (u' : ℝ),
      c.symm x' = (y', -u') → 0 ≤ u' → u' ≤ c₀ → ((y', -u') : Y × ℝ) ∈ (univ : Set Y) ×ˢ Icc (-R / 2) ε →
      ‖neckWeight c (fun _ => 1) x • cylCommutatorD2Kernel4 WY WM h oY c c.symm ψ t x x'‖ ≤
        D * (1 / t) ^ N * Real.exp (-δ ^ 2 / (8 * t)) := by
  classical
  set A := (univ : Set Y) ×ˢ Icc (-R / 2) ε
  set C := K ∩ c '' A
  have hAc : IsCompact A := isCompact_univ.prod isCompact_Icc
  have hcA : IsCompact (c '' A) := hAc.image_of_continuousOn (c.contMDiffOn.continuousOn.mono hwS)
  have hC : IsCompact C := hK.inter_right hcA.isClosed
  have hCT : C ⊆ c.target := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hx.2
    exact c.toPartialEquiv.map_source (hwS hp)
  obtain ⟨BE, hBE⟩ := hC.exists_bound_of_continuousOn
    ((continuousOn_embPlus WY WM h oY c.symm c.open_target c.symm.contMDiffOn).mono hCT)
  have hext : ContinuousOn (fun p => (extrEven WY WM c p).prod (extrOdd WY WM c p)) A :=
    ContinuousOn.clm_prod' ((continuousOn_extrEven WY WM c c.open_source c.contMDiffOn).mono hwS)
      ((continuousOn_extrOdd WY WM c c.open_source c.contMDiffOn).mono hwS)
  obtain ⟨BX, hBX⟩ := hAc.exists_bound_of_continuousOn hext
  obtain ⟨K₁, N, hK₁, hblk⟩ := exists_norm_cylCommutatorD2Block_le WY h oY hψ hB
  refine ⟨max BE 0 * K₁ * max BX 0, N, by positivity, fun t ht ht1 x hx x' y' u' hx' hu' huc hA' => ?_⟩
  have hGδ := (Real.exp_pos (-δ ^ 2 / (8 * t))).le
  have hRHS : 0 ≤ max BE 0 * K₁ * max BX 0 * (1 / t) ^ N * Real.exp (-δ ^ 2 / (8 * t)) := by
    positivity
  have hO : IsOpen {u : ℝ | R / 2 < u ∨ u < -ε} :=
    (isOpen_lt continuous_const continuous_id).union (isOpen_lt continuous_id continuous_const)
  have hd := iterate_deriv_eq_zero_of_eqOn_zero hO (fun u hu => hu.elim (hψ0 u) (hψε u))
  by_cases hxt : x ∈ c.target
  · have hwx : neckWeight c (fun _ => 1) x = 1 := by simp only [neckWeight, hxt, ↓reduceIte]
    rw [hwx, one_smul]
    set s := (c.symm x).2
    have hcx : c (c.symm x) = x := c.toPartialEquiv.right_inv hxt
    by_cases hwin : -R / 2 ≤ s ∧ s ≤ ε
    · have hs0 : s ≤ 0 := hKs _ (c.toPartialEquiv.map_target hxt) (by rw [hcx]; exact hx) hwin.1
        hwin.2
      by_cases hua : -s < a
      · have hq : ∀ j ∈ Finset.Icc 1 4, deriv^[j] ψ (cylPoint c.symm x).1 = 0 := fun j hj =>
          hψa _ (by show (0:ℝ) ≤ -s; linarith) hua j hj
        unfold cylCommutatorD2Kernel4
        rw [cylCommutatorD2Block_eq_zero WY h oY hψ ht hq]
        simpa using hRHS
      · push Not at hua
        have hxC : x ∈ C := ⟨hx, c.symm x, ⟨mem_univ _, hwin.1, hwin.2⟩, hcx⟩
        have hp : cylPoint c.symm x' = (u', y') := by unfold cylPoint; rw [hx', neg_neg]
        have hb := hblk t ht ht1 (cylPoint c.symm x) (cylPoint c.symm x')
          (by show (0:ℝ) ≤ -s; linarith) (by rw [hp]; exact hu')
        rw [hp] at hb
        have hsep : δ ^ 2 ≤ ((cylPoint c.symm x).1 - u') ^ 2 := by
          show δ ^ 2 ≤ (-s - u') ^ 2
          nlinarith
        have hG : Real.exp (-((cylPoint c.symm x).1 - u') ^ 2 / (8 * t)) ≤
            Real.exp (-δ ^ 2 / (8 * t)) := by
          rw [Real.exp_le_exp]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hE : ‖embPlus WY WM h oY c.symm x‖ ≤ max BE 0 := (hBE x hxC).trans (le_max_left _ _)
        have hX : ‖(extrEven WY WM c (c.symm x')).prod (extrOdd WY WM c (c.symm x'))‖ ≤ max BX 0 := by
          rw [hx']; exact (hBX _ hA').trans (le_max_left _ _)
        unfold cylCommutatorD2Kernel4
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
          (norm_nonneg _)).trans ?_
        calc ‖embPlus WY WM h oY c.symm x‖ * (‖cylCommutatorD2Block WY h oY ψ t (cylPoint c.symm x)
              (cylPoint c.symm x')‖ * ‖(extrEven WY WM c (c.symm x')).prod
                (extrOdd WY WM c (c.symm x'))‖)
            ≤ max BE 0 * ((K₁ * (1 / t) ^ N * Real.exp (-δ ^ 2 / (8 * t))) * max BX 0) := by
              rw [hp]
              gcongr
              exact hb.trans (by gcongr)
          _ = _ := by ring
    · have hq : ∀ j ∈ Finset.Icc 1 4, deriv^[j] ψ (cylPoint c.symm x).1 = 0 := fun j _ =>
        hd j _ (by
          show R / 2 < -s ∨ -s < -ε
          rw [not_and_or, not_le, not_le] at hwin
          rcases hwin with hw | hw
          · left; linarith
          · right; linarith)
      unfold cylCommutatorD2Kernel4
      rw [cylCommutatorD2Block_eq_zero WY h oY hψ ht hq]
      simpa using hRHS
  · simp only [neckWeight, hxt, ↓reduceIte, zero_smul, norm_zero]
    exact hRHS

end CommD2Column

end Collar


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
theorem formVec4_cylCommutatorD2Column {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) {R ε : ℝ}
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) {B : ℝ} (hB : ∀ j ∈ Finset.Icc 1 4, ∀ x, |deriv^[j] ψ x| ≤ B)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {y' : Y} {u' : ℝ}
    (hu' : 0 ≤ u') {x' : M} (hx' : c.symm x' = (y', -u')) (b : Whitney.FormFibre4 WM.n)
    {x : M} (hxK : x ∈ K) :
    formVec4 WM (neckPushT c
        (modeSeriesPlus h oY (modeData_commD2Even WY h oY hψ ht u' y'
            (extrEven WY WM c (y', -u') b)) +
          modeSeriesPlus h oY (modeData_commD2Odd WY h oY hψ ht u' y'
            (extrOdd WY WM c (y', -u') b)))) x =
      neckWeight c (fun _ => 1) x • cylCommutatorD2Kernel4 WY WM h oY c c.symm ψ t x x' b := by
  classical
  obtain ⟨K₁, N, hK₁, hU⟩ := exists_modeCommutatorD2_uniform_bound h oY hψ hB
  obtain ⟨Mb, hMb, -, hMb0, hdom⟩ := hU t ht ht1
  have hdom' : ∀ i s y, s ≤ 0 → |modeCommutatorD2 ψ (evenSigEigenvalue h oY i) u' t s| *
      Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y') ≤ Mb i := by
    intro i s y hs
    have := hdom i u' s y y' (by linarith) hu'
    refine this.trans ?_
    have hE : Real.exp (-(-s - u') ^ 2 / (8 * t)) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (-s - u')]) (by positivity))
    exact mul_le_of_le_one_right (hMb0 i) hE
  have hsE : ∀ s y, s ≤ 0 → Summable fun i =>
      WY.modeKernelTerm h (modeCommutatorD2 ψ (evenSigEigenvalue h oY i) u' t s)
        (evenSigForm h oY i) y y' := fun s y hs =>
    summable_evenModeKernelTerm WY h oY hMb fun i => hdom' i s y hs
  have hsO : ∀ s y, s ≤ 0 → Summable fun i =>
      WY.oddModeKernelTerm h (modeCommutatorD2 ψ (evenSigEigenvalue h oY i) u' t s)
        (evenOddStar h oY (evenSigForm h oY i)) y y' := fun s y hs =>
    summable_oddModeKernelTerm WY h oY hMb fun i => hdom' i s y hs
  refine formVec4_modeColumn_gen WY WM h oY g o c hc hwS hwV hKs (extrEven WY WM c (y', -u') b)
    (extrOdd WY WM c (y', -u') b)
    (P := fun i s => modeCommutatorD2 ψ (evenSigEigenvalue h oY i) u' t s)
    (fun i s hs => modeCommutatorD2_eq_zero_off hψ0 hψε _ u' t hs) (fun _ => 1)
    (fun i s => modeCommutatorD2 ψ (evenSigEigenvalue h oY i) u' t s) (fun _ _ _ _ _ => (one_mul _).symm)
    hsE hsO
    (fun x => neckWeight c (fun _ => 1) x • cylCommutatorD2Kernel4 WY WM h oY c c.symm ψ t x x' b)
    (fun y s hp _ _ _ => ?_) (fun x hx => ?_)
    (modeData_commD2Even WY h oY hψ ht u' y' (extrEven WY WM c (y', -u') b))
    (modeData_commD2Odd WY h oY hψ ht u' y' (extrOdd WY WM c (y', -u') b)) hxK
  · rw [neckWeight_apply_of_mem c _ hp, one_smul, one_smul]
    unfold cylCommutatorD2Kernel4 cylCommutatorD2Block
    rw [cylPoint_apply_of_source c hp, cylPoint_of_inverse_eq c hx', hx']
    simp only [Whitney.Data.modeKernelSeries, Whitney.Data.oddModeKernelSeries, neg_neg]
    rfl
  · by_cases hxt : x ∈ c.target
    · have hs := hx.resolve_left (not_not.mpr hxt)
      have hO : IsOpen {u : ℝ | R / 2 < u ∨ u < -ε} :=
        (isOpen_lt continuous_const continuous_id).union (isOpen_lt continuous_id continuous_const)
      have hz : ∀ u ∈ {u : ℝ | R / 2 < u ∨ u < -ε}, ψ u = 0 := fun u hu =>
        hu.elim (hψ0 u) (hψε u)
      have hd := iterate_deriv_eq_zero_of_eqOn_zero hO hz
      have hq : ∀ j ∈ Finset.Icc 1 4, deriv^[j] ψ (cylPoint c.symm x).1 = 0 := fun j _ =>
        hd j _ (by
          show R / 2 < -(c.symm x).2 ∨ -(c.symm x).2 < -ε
          rcases hs with hs | hs
          · left; linarith
          · right; linarith)
      unfold cylCommutatorD2Kernel4
      rw [cylCommutatorD2Block_eq_zero WY h oY hψ ht hq]
      simp
    · simp only [neckWeight, hxt, ↓reduceIte, zero_smul]

end CommD2ColumnValue

end Collar

end IndexTheory
