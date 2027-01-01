/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingEntropyScaling
import RicciFlow.Bamler.Structure.SplittingStaticRadiusRestriction
import RicciFlow.Bamler.Structure.SelfsimilarGoodScale
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction

/-! # Almost maximal entropy at a uniformly comparable original scale

The full entropy step of `Prop_eps_regularity_np2`, arXiv v2: the original strong
splitting and literal static conditions imply almost maximal Nash entropy at a
scale bounded below uniformly. No selfsimilarity or good scale is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure
universe u v w

/-- Original strong full-dimensional splitting and literal staticity force a
uniformly comparable scale of almost maximal original Nash entropy. Both the
positive tolerance and positive radius fraction are chosen before all geometry;
selfsimilarity, connectedness and the inner carrier/kernel restriction are derived. -/
theorem exists_pos_strongSplitting_good_entropy_scale (n : ℕ) (hn : 0 < n)
    (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ θ : ℝ, 0 < σ ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ (E : Type u) (H : Type v) (M : Type w)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [I.Boundaryless], Module.finrank ℝ E = n →
      ∀ (J : RealTimeInterval) (S : SolutionOn (I := I) (M := M) J)
      (K : KernelFunction M) (a b T δ r : ℝ) (p : M)
      (y : Fin (Module.finrank ℝ E) → ℝ → M → ℝ),
      IsStrongSplittingMap S.base.metric K T δ r p y →
      IsAlmostStatic S K T δ r p →
      IsSolutionOn S → IsEvolvingHeatKernel S.base.metric a b K →
      MetricFamilyLocallySmoothOn S.base.metric a b →
      a ≤ splittingStart T δ r → T ≤ b → Ioo a T ⊆ J.regular → δ ≤ σ →
      -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
      ∃ ρ : ℝ, ρ ∈ Icc (θ * r) r ∧
        -ε ≤ pointedNashEntropy S.base.metric K (T - ρ ^ 2) T p   := by
  obtain ⟨d, hd, hh⟩ := exists_pos_strongSplitting_nash_lower_bound_all_radii.{u,v,w} n hn Y hε
  let η := min d (1 / 2)
  have hη : 0 < η := lt_min hd (by norm_num)
  have hηone : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let θ := (1 / 2 : ℝ) ^ selfsimilarBadScaleBound n Y η (1 / 2)
  have hθ : 0 < θ := pow_pos (by norm_num) _
  have hθone : θ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let σ := η * θ ^ 2
  have hσ : 0 < σ := mul_pos hη (sq_pos_of_pos hθ)
  refine ⟨σ, θ, hσ, hθ, hθone, ?_⟩
  intro E H M _ _ _ _ I _ _ _ _ _ _ hdim J S K a b T δ r p y hy hst hS hK hg ha hTb
    hflow hsmall hanchor
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact hn.ne'⟩
  have hr : 0 < r := hst.radius_pos
  let a₀ := splittingStart T δ r
  have ha₀T : a₀ < T := (splitting_time_order hst.epsilon_pos hst.epsilon_lt_one hr).1.trans
    (splitting_time_order hst.epsilon_pos hst.epsilon_lt_one hr).2
  let : PreconnectedSpace M := hK.preconnectedSpace ((ha.trans_lt ha₀T).trans_le hTb)
  let : ConnectedSpace M := ⟨⟨p⟩⟩
  have hK₀ : IsEvolvingHeatKernel S.base.metric a₀ T K := hK.restrict hg ha ha₀T hTb
  have hg₀ : MetricFamilyLocallySmoothOn S.base.metric a₀ T := hg.mono ha hTb
  have hflow₀ : Ioo a₀ T ⊆ J.regular :=
    (Ioo_subset_Ioo ha le_rfl).trans hflow
  have har : a₀ ≤ T - r ^ 2 := by
    have hi := (one_le_inv₀ hst.epsilon_pos).mpr hst.epsilon_lt_one.le
    exact sub_le_sub_left (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hi (sq_nonneg r)) T
  obtain ⟨ρ, hρ, hss⟩ := exists_selfsimilar_scale_in_uniform_interval S hS hK₀ hg₀ le_rfl
    hflow₀ hst.time_domain har ⟨hη, hηone⟩ hr (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
    p hanchor
  have hρbounds : ρ ∈ Icc (θ * r) r := by simpa only [hdim, θ] using hρ
  have hρpos : 0 < ρ := (mul_pos hθ hr).trans_le hρbounds.1
  have hbudget : δ * r ^ 2 ≤ η * ρ ^ 2 := by
    calc
      _ ≤ (η * θ ^ 2) * r ^ 2 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg r)
      _ = η * (θ * r) ^ 2 := by ring
      _ ≤ η * ρ ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hθ.le hr.le) hρbounds.1 2) hη.le
  have hyρ := hy.restrict_radius hst.epsilon_pos hρpos hρbounds.2 hbudget
  have hstρ := hst.restrict_radius hρpos hρbounds.2 hbudget hηone
  have hδη : δ ≤ η := by
    have hs : θ ^ 2 ≤ 1 := pow_le_one₀ hθ.le hθone
    exact hsmall.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs hη.le)
  have hρsq : ρ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hρpos.le hρbounds.2 2
  have haρ : a₀ ≤ splittingStart T η ρ :=
    sub_le_sub_left (mul_le_mul (inv_anti₀ hst.epsilon_pos hδη) hρsq
      (sq_nonneg _) (inv_nonneg.mpr hst.epsilon_pos.le)) T
  have hτr : r ^ 2 ∈ Ioc (0 : ℝ) (T - a₀) := ⟨sq_pos_of_pos hr, by linarith only [har]⟩
  have hτρ : ρ ^ 2 ∈ Ioc (0 : ℝ) (T - a₀) := ⟨sq_pos_of_pos hρpos, hρsq.trans hτr.2⟩
  have hanchorρ := hanchor.trans
    (pointedNashEntropy_antitoneOn_scale S hS hK₀ hg₀ le_rfl hflow₀ hst.time_domain
      (by rw [hdim]; exact hn) p hτρ hτr hρsq)
  refine ⟨ρ, hρbounds, ?_⟩
  exact hh E H M I hdim J S K a₀ T T η ρ p y hyρ hss hstρ hS hK₀ hg₀ haρ le_rfl
    hflow₀ (min_le_left _ _) hanchorρ

end RicciFlow.Bamler.Structure
