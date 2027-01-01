/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingGoodEntropyScale
import RicciFlow.Bamler.Regularity.CanonicalEntropyRegularity

/-! # Preliminary curvature regularity from original strong splitting

Canonical-dimensional original-domain form of `Prop_eps_regularity_np2`,
arXiv:2009.03243v2. The original literal almost-static predicate, original kernel
and original two-sided curvature radius are retained. The completed Bamler-I
Theorem10.2 is applied at a derived uniformly comparable entropy scale.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Regularity
open scoped Manifold ContDiff ENNReal

universe u
namespace RicciFlow.Bamler.Structure

/-- A dimension/entropy-dependent positive threshold gives the original two-sided
curvature bound from literal staticity and full-dimensional strong splitting.
No selfsimilarity, auxiliary scale, analytic estimate or curvature bound is input.
The constant precedes every compact canonical-model manifold and original flow. -/
theorem exists_canonical_strongSplitting_curvature_scale (n : ℕ) (Y : ℝ) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
        [T2Space M] [CompactSpace M]
        (D : RealTimeInterval)
        (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M) D),
        OrdConnected D.carrier → interior D.carrier ⊆ D.regular →
        RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
        ∀ K : KernelFunction M, IsEvolvingHeatKernelOn S.base.metric D.carrier K →
        ∀ (p : M) (T δ r : ℝ),
          IsAlmostStatic S K T δ r p → IsStronglySplit S.base.metric K T δ r p (n : ℤ) →
          δ ≤ σ → -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
          ENNReal.ofReal (δ * r) ≤ curvatureRadius S p T := by
  by_cases hn : 0 < n
  · obtain ⟨e, he, _, hreg⟩ := exists_canonical_entropy_regularity_scale.{u} n hn
    obtain ⟨d, θ, hd, hθ, _, hEntropy⟩ :=
      exists_pos_strongSplitting_good_entropy_scale.{0,0,u} n hn Y he
    let σ := min d (min 1 (e * θ))
    have hσ : 0 < σ := lt_min hd (lt_min (by norm_num) (mul_pos he hθ))
    refine ⟨σ, hσ, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    intro M _ _ _ _ _ D S hinterval hregular hflow K hK p T δ r hstatic hstrong hsmall hanchor
    let a := splittingStart T δ r
    have hr : 0 < r := hstatic.radius_pos
    have hat : a < T := (splitting_time_order hstatic.epsilon_pos hstatic.epsilon_lt_one hr).1.trans
      (splitting_time_order hstatic.epsilon_pos hstatic.epsilon_lt_one hr).2
    have hS : IsSolutionOn S :=
      hflow.isSolutionOn_of_ordConnected hinterval hat hstatic.time_domain
    have hKslab : IsEvolvingHeatKernel S.base.metric a T K := hK a T hat hstatic.time_domain
    have hg : MetricFamilyLocallySmoothOn S.base.metric a T :=
      metricFamilyLocallySmoothOn_of_locallySmoothOn
        hflow.metric_local_extension hstatic.time_domain
    have hregularSlab : Ioo a T ⊆ D.regular :=
      ((isOpen_Ioo.subset_interior_iff).mpr
        (Ioo_subset_Icc_self.trans hstatic.time_domain)).trans hregular
    let : PreconnectedSpace M := hKslab.preconnectedSpace hat
    let : ConnectedSpace M := ⟨⟨p⟩⟩
    have hcoords : ∃ y : Fin n → ℝ → M → ℝ,
        IsStrongSplittingMap S.base.metric K T δ r p y := by
      simpa only [IsStronglySplit, Int.toNat_natCast] using hstrong
    obtain ⟨y, hy⟩ := hcoords
    have h := hEntropy (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) M
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (by simp) D S K a T T δ r p
    rw [finrank_euclideanSpace_fin] at h
    obtain ⟨ρ, hρ, hN⟩ := h y hy hstatic hS hKslab hg le_rfl le_rfl hregularSlab
      (hsmall.trans (min_le_left _ _)) hanchor
    have hρpos : 0 < ρ := (mul_pos hθ hr).trans_le hρ.1
    have har : a ≤ T - r ^ 2 := by
      have hi := (one_le_inv₀ hstatic.epsilon_pos).mpr hstatic.epsilon_lt_one.le
      exact sub_le_sub_left (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hi (sq_nonneg r)) T
    have hwindow : Icc (T - ρ ^ 2) T ⊆ D.carrier :=
      (Icc_subset_Icc (har.trans (sub_le_sub_left
        (pow_le_pow_left₀ hρpos.le hρ.2 2) T)) le_rfl).trans hstatic.time_domain
    have hcurv := hreg M D S hinterval hregular hflow K hK p T ρ hρpos hwindow hN
    have hδe : δ ≤ e * θ := hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hbound : δ * r ≤ e * ρ := calc
      _ ≤ (e * θ) * r := mul_le_mul_of_nonneg_right hδe hr.le
      _ = e * (θ * r) := mul_assoc _ _ _
      _ ≤ e * ρ := mul_le_mul_of_nonneg_left hρ.1 he.le
    exact (ENNReal.ofReal_le_ofReal hbound).trans hcurv
  · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    refine ⟨1, by norm_num, le_rfl, ?_⟩
    intro M _ _ _ _ _ D S _ _ _ _ _ p T δ r _ _ _ _
    rw [curvatureRadius_eq_top_of_finrank_le_one S (by simp) p T]
    exact le_top

end RicciFlow.Bamler.Structure
