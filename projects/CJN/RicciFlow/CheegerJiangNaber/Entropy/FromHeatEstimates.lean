/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.ConstructedCutoff
import RicciFlow.CheegerJiangNaber.Entropy.LocalFromGaussian
import RicciFlow.CheegerJiangNaber.Heat.EstimatesContract

/-! Theorem 4.22(1) as a precise consequence of the open heat-estimate theorem.
The cutoff is constructed from the actual lower-Ricci geometry. Constants and
one shared analytic setup are chosen before the entropy center and time. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
  Geometry.Riemannian Geometry.Riemannian.BonnetMyers

universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The precise local entropy dissipation conclusion, with the actual complete
noncollapsed geometry. This proposition is not asserted without heat estimates. -/
def LocalEntropyDissipationTheorem (n : ℕ) (v : ℝ) : Prop :=
  ∃ Cerror : ℝ, 0 < Cerror ∧ ∀ δ : ℝ, 0 < δ →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (p : M), RiemannianMetricComplete g →
    RicciBoundedBelow g (-((n : ℝ) - 1) * δ ^ 2) →
    (∀ r : ℝ, 0 < r → r ≤ δ⁻¹ →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v * r ^ n ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p r)) →
    ∃ A : LocalEntropySetup g p δ (entropyCutoffConstant n),
      ∀ x ∈ riemannianBallOf g p (δ⁻¹ / 2),
      (∀ t ∈ Ioc 0 ((δ⁻¹) ^ 2),
        deriv (fun s => A.entropy n Cerror s x) t ≤
          -2 * t * localizedCorrectedDissipation g n A.kernel.density A.cutoff.value δ t x ∧
        -2 * t * localizedCorrectedDissipation g n A.kernel.density A.cutoff.value δ t x ≤ 0) ∧
      AntitoneOn (fun s => A.entropy n Cerror s x) (Ioc 0 ((δ⁻¹) ^ 2)) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → b ≤ (δ⁻¹) ^ 2 →
        (∫ t in a..b, 2 * t *
          localizedCorrectedDissipation g n A.kernel.density A.cutoff.value δ t x) ≤
            A.entropy n Cerror a x - A.entropy n Cerror b x)

/-- In dimension at least two, the epsilon=2 instance of the geometric heat
estimate theorem implies the full local entropy dissipation theorem. No cutoff,
boundary-integral bound or endpoint-integrability oracle is supplied. -/
theorem localEntropyDissipation_of_heatEstimates (n : ℕ) (hn : 2 ≤ n) (v : ℝ)
    (hheat : GaussianHeatKernelEstimates.{u} n v 2) :
    LocalEntropyDissipationTheorem.{u} n v := by
  obtain ⟨C, hC, hK⟩ := hheat
  have hn0 : 0 < n := by omega
  obtain ⟨Cerror, herror, hlocal⟩ := exists_uniform_local_entropy_constant.{u}
    n hn0 C (entropyCutoffConstant n) hC.le (entropyCutoffConstant_pos hn0).le
  refine ⟨Cerror, herror, ?_⟩
  intro δ hδ M _ _ _ _ _ _ _ g p hg hRic hvol
  have hn' : 2 ≤ Module.finrank ℝ (Euc n) := by simpa using hn
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  have hRic' : RicciBoundedBelow g
      (-((Module.finrank ℝ (Euc n) : ℝ) - 1) * δ ^ 2) := by simpa using hRic
  have hRicNat : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * δ ^ 2) := by
    simpa only [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] using hRic
  obtain ⟨K, hKg⟩ := hK δ hδ M g p hg hRicNat hvol
  let φ : EntropyCutoff g p δ (entropyCutoffConstant n) := by
    simpa using constructedEntropyCutoff g hg hn' p hδ hRic'
  let A : LocalEntropySetup g p δ (entropyCutoffConstant n) := ⟨K, φ⟩
  refine ⟨A, ?_⟩
  intro x hx
  have hT : 0 < (δ⁻¹) ^ 2 := sq_pos_of_pos (inv_pos.mpr hδ)
  have hscale : δ ^ 2 * (δ⁻¹) ^ 2 ≤ 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hδ.ne', one_pow]
  have hlog (t : ℝ) (ht : t ∈ Ioc 0 ((δ⁻¹) ^ 2))
      (y : M) (hy : y ∈ riemannianBallOf g p (3 * δ⁻¹)) :
      GaussianLogBoundsAt g n K.density C t x y := by
    have hi : 0 < δ⁻¹ := inv_pos.mpr hδ
    have hx10 : x ∈ riemannianBallOf g p (10 * δ⁻¹) :=
      (show riemannianEDistOf g p x < ENNReal.ofReal (δ⁻¹ / 2) from hx).trans_le
        (ENNReal.ofReal_le_ofReal (by linarith))
    have hy10 : y ∈ riemannianBallOf g p (10 * δ⁻¹) :=
      (show riemannianEDistOf g p y < ENNReal.ofReal (3 * δ⁻¹) from hy).trans_le
        (ENNReal.ofReal_le_ofReal (by linarith))
    obtain ⟨⟨hlo, hup⟩, hgrad, hlaplo, hlapup⟩ :=
      hKg t ht.1 (by nlinarith only [ht.2, hT]) x hx10 y hy10
    constructor
    · simpa only [show (4 : ℝ) + 2 = 6 by norm_num] using hlo
    · simpa only [show (4 : ℝ) - 2 = 2 by norm_num] using hup
    · simpa only [show (4 : ℝ) - 2 = 2 by norm_num, normGradSqFun_def] using hgrad
    · simpa only [show (4 : ℝ) + 2 = 6 by norm_num] using hlaplo
    · simpa only [show (4 : ℝ) - 2 = 2 by norm_num] using hlapup
  obtain ⟨hd, hm, he⟩ := hlocal δ hδ M g hg p K φ hRic ((δ⁻¹) ^ 2) hT hscale x hx hlog
  refine ⟨?_, hm, he⟩
  intro t ht
  refine ⟨hd t ht, ?_⟩
  have hnonneg : 0 ≤ localizedCorrectedDissipation g n K.density φ.value δ t x := by
    have hh := K.hessianEnergy_le_correctedDissipation φ.smooth φ.compact_support
      φ.nonneg δ hRic' ht.1 x
    have hz := localizedHessianDefectEnergy_nonneg g (Module.finrank ℝ (Euc n))
      K.density φ.nonneg t x
    simpa using hz.trans hh
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith only [ht.1]) hnonneg

end CheegerJiangNaber
