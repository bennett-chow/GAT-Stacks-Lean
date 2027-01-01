/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.Setup
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.ScaledRicciCutoff

/-! Construct the actual entropy cutoff from the frozen CN2015 Poisson-cutoff
theorem. The scale is δ⁻¹ and the curvature bound is -(n-1)δ². The construction
requires dimension at least two and no heat kernel or noncollapse hypothesis. -/

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Analysis

/-- The sum of the two actual derivative bounds, depending only on dimension. -/
def entropyCutoffConstant (n : ℕ) : ℝ := 2 * ricciCutoffBound n

/-- Positivity of the dimension-only entropy cutoff constant. -/
theorem entropyCutoffConstant_pos {n : ℕ} (hn : 0 < n) : 0 < entropyCutoffConstant n :=
  mul_pos (by norm_num) (ricci_cutoff_bound_pos hn)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]

/-- The complete lower-Ricci geometry constructs every field of the entropy
cutoff. Its support is strictly inside the required open outer ball. -/
theorem nonempty_entropyCutoff (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E) (p : M)
    {δ : ℝ} (hδ : 0 < δ)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2)) :
    Nonempty (EntropyCutoff g p δ (entropyCutoffConstant (Module.finrank ℝ E))) := by
  have hnat : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcoef : -((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (δ⁻¹) ^ 2 =
      -((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2 := by
    rw [hnat, div_eq_mul_inv, inv_pow, inv_inv]
  have hlocal : ricciBoundedBelowOn g (riemannianBallOf g p (6 * δ⁻¹))
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (δ⁻¹) ^ 2) := by
    rw [hcoef]
    exact fun y _hy v => hRic y v
  obtain ⟨φ, hφ, hc, hs, hrange, hone, hgrad, hlap⟩ :=
    exists_smooth_ricci_cutoff_at_radius g hg hn p (inv_pos.mpr hδ) hlocal
  refine ⟨⟨φ, hφ, hc, fun y => (hrange y).1, fun y => (hrange y).2, ?_, ?_, ?_⟩⟩
  · intro y hy
    apply hone
    exact (show riemannianEDistOf g p y < ENNReal.ofReal δ⁻¹ from hy).le
  · intro y hy
    have hh := hs (subset_tsupport φ hy)
    exact hh.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * δ⁻¹)).mpr
      (by have hi := inv_pos.mpr hδ; linarith : 3 / 2 * δ⁻¹ < 2 * δ⁻¹))
  · intro y
    have hb := add_le_add (hlap y) (hgrad y)
    simpa only [div_eq_mul_inv, inv_pow, inv_inv, normGradSqFun_def,
      entropyCutoffConstant, ← two_mul, mul_assoc] using hb

/-- A definite choice of the constructed cutoff, with no assumed cutoff datum. -/
def constructedEntropyCutoff (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E) (p : M)
    {δ : ℝ} (hδ : 0 < δ)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2)) :
    EntropyCutoff g p δ (entropyCutoffConstant (Module.finrank ℝ E)) :=
  Classical.choice (nonempty_entropyCutoff g hg hn p hδ hRic)

/-- A kernel is now the only additional datum needed to form a local entropy
setup in this geometric range; the cutoff is constructed from the metric. -/
def constructedLocalEntropySetup (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E) (p : M)
    {δ : ℝ} (hδ : 0 < δ)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (K : PositiveHeatKernel g) :
    LocalEntropySetup g p δ (entropyCutoffConstant (Module.finrank ℝ E)) :=
  ⟨K, constructedEntropyCutoff g hg hn p hδ hRic⟩

end CheegerJiangNaber
