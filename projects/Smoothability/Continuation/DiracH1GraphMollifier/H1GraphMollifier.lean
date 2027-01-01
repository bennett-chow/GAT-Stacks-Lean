import Continuation.DiracH1GraphMollifier.DifferentiatedWeakEquation
import Continuation.DiracH1GraphMollifier.WeakMollifier
import Continuation.DiracH1GraphMollifier.CompactCoefficientLpLimit
import Continuation.DiracFirstJet.Donor.SmoothCommutator

/-! Selected literal donor declarations. Exact fixed Git ranges, hashes,
accepted API reuse and source-only status are recorded in source-provenance.json. -/
noncomputable section
namespace IndexTheory.Index.H1GraphMollifier
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open FirstOrderGraphMollification L2ApproximateIdentity WeakMollifier
open DifferentiatedWeakEquation FirstOrderSmoothCommutator CompactCoefficientLpLimit
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

/-- A first partial of the ACTUAL classical operator image converges to the
supplied first weak partial of its original RHS, using the same kernel. -/
theorem tendsto_partial_firstOrder_mollify_sub
    (l : Fin d) (U : Lp V 2 (volume : Measure E))
    (Uj : Fin d → Lp V 2 (volume : Measure E))
    (F Fl : Lp W 2 (volume : Measure E))
    (hU : ∀ j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj j x)) (fun x => L (U x)) Set.univ)
    (hF : ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (Fl x)) (fun x => L (F x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hac : ∀ j, HasCompactSupport (a j))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hw : WeakEquation volume a b dirs U F)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1) :
    Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) x (dirs l)) - ⇑Fl)
      2 volume) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨G,hG,hwG⟩ := exists_Lp_differentiated_rhs l U Uj F Fl hU hF ha hac hb hbc hw
  let A (ε : ℝ) : E → W := firstOrder a b dirs (mollify volume ρ ε (Uj l)) - ⇑G
  let B (ε : ℝ) (j : Fin d) : E → W := fun x =>
    (fderiv ℝ (a j) x (dirs l)) (mollify volume ρ ε (Uj j) x) -
      (fderiv ℝ (a j) x (dirs l)) (Uj j x)
  let C (ε : ℝ) : E → W := fun x =>
    (fderiv ℝ b x (dirs l)) (mollify volume ρ ε U x) - (fderiv ℝ b x (dirs l)) (U x)
  have hA : Tendsto (fun ε => eLpNorm (A ε) 2 volume) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_graph_mollify_of_compact_coefficients volume ha hac hb hbc dirs
      (Lp.memLp (Uj l)) (Lp.memLp G) hwG hρ hc hn hm).2
  have hmeas (Q : Lp V 2 (volume : Measure E)) :
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        AEStronglyMeasurable (fun x => mollify volume ρ ε Q x - Q x) volume := by
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    exact (((scalar_kernel_bound volume hρ.continuous hc hn hm hε Q (Lp.memLp Q)).2.1).sub
      (Lp.memLp Q)).aestronglyMeasurable
  have hB (j : Fin d) : Tendsto (fun ε => eLpNorm (B ε j) 2 volume) (𝓝[>] 0) (𝓝 0) :=
    tendsto_eLpNorm_compact_coefficient_apply
      (((ha j).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hac j).fderiv_apply ℝ (dirs l)) (hmeas (Uj j))
      (tendsto_mollify_sub_eLpNorm volume hρ hc hn hm (Uj j) (Lp.memLp (Uj j)))
  have hC : Tendsto (fun ε => eLpNorm (C ε) 2 volume) (𝓝[>] 0) (𝓝 0) :=
    tendsto_eLpNorm_compact_coefficient_apply
      ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hbc.fderiv_apply ℝ (dirs l)) (hmeas U)
      (tendsto_mollify_sub_eLpNorm volume hρ hc hn hm U (Lp.memLp U))
  have hsum : Tendsto (fun ε => ∑ j, eLpNorm (B ε j) 2 volume) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => hB j)
  have hlim := (hA.add hsum).add hC
  simp only [add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  have hu : ContDiff ℝ ∞ (mollify volume ρ ε U) :=
    contDiff_mollify volume hρ hc hε (Lp.memLp U)
  have hjet (j : Fin d) : (fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs j)) =
      mollify volume ρ ε (Uj j) :=
    funext fun y => fderiv_mollify_eq_mollify_weak_partial j U (Uj j) (hU j) hρ hc hε y
  have hclass (x : E) :
      fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) x (dirs l) =
        firstOrder a b dirs (mollify volume ρ ε (Uj l)) x +
          (∑ j, (fderiv ℝ (a j) x (dirs l)) (mollify volume ρ ε (Uj j) x)) +
            (fderiv ℝ b x (dirs l)) (mollify volume ρ ε U x) := by
    rw [derivative_firstOrder a b dirs
      (fun j => (ha j).differentiable (by simp) x)
      (hb.differentiable (by simp) x) hu.contDiffAt (dirs l), hjet l]
    simp_rw [fderiv_mollify_eq_mollify_weak_partial _ U _ (hU _) hρ hc hε]
  have he : ((fun x => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) x (dirs l)) - ⇑Fl)
      =ᵐ[volume] A ε + (∑ j, B ε j) + C ε := by
    filter_upwards [hG] with x hx
    simp only [A, B, C, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    rw [hclass, hx, Finset.sum_sub_distrib]
    abel
  rw [eLpNorm_congr_ae he]
  exact (eLpNorm_add_le (by norm_num)).trans
    ((add_le_add (eLpNorm_add_le (by norm_num)) le_rfl).trans
      (add_le_add (add_le_add le_rfl (eLpNorm_sum_le (by norm_num))) le_rfl))

/-- Value and ALL first jets of both the same canonical mollification and
its actual first-order image converge in the original ordinary L2 norms. -/
theorem tendsto_h1_graph_mollify
    (U : Lp V 2 (volume : Measure E)) (Uj : Fin d → Lp V 2 (volume : Measure E))
    (F : Lp W 2 (volume : Measure E)) (Fj : Fin d → Lp W 2 (volume : Measure E))
    (hU : ∀ j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj j x)) (fun x => L (U x)) Set.univ)
    (hF : ∀ j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Fj j x)) (fun x => L (F x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hac : ∀ j, HasCompactSupport (a j))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hw : WeakEquation volume a b dirs U F)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1) :
    Tendsto (fun ε : ℝ => eLpNorm (mollify volume ρ ε U - ⇑U) 2 volume)
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (mollify volume ρ ε U) x (dirs j)) - ⇑(Uj j)) 2 volume)
      (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε : ℝ => eLpNorm (firstOrder a b dirs (mollify volume ρ ε U) - ⇑F) 2 volume)
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) x (dirs j)) - ⇑(Fj j))
        2 volume) (𝓝[>] 0) (𝓝 0)) := by
  have hg := tendsto_graph_mollify_of_compact_coefficients volume ha hac hb hbc dirs
    (Lp.memLp U) (Lp.memLp F) hw hρ hc hn hm
  exact ⟨hg.1, fun j => (tendsto_mollify_and_partial_sub_eLpNorm j U (Uj j)
    (hU j) hρ hc hn hm).2, hg.2, fun j =>
      tendsto_partial_firstOrder_mollify_sub j U Uj F (Fj j) hU (hF j) ha hac hb hbc hw hρ hc hn hm⟩

end IndexTheory.Index.H1GraphMollifier
