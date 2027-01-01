/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Distribution.StructureJacobiLimit

/-! # Lie identities from actual approximate structure equations

The structure tensors may vary with both the point and the iteration. Their
constant limit is proved skew and Jacobi from the actual exterior derivatives
of the smooth approximations and a vanishing residual. Neither identity is an
assumption. Surjectivity of the limiting coframe at one point suffices.
-/

noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace ContinuousLinearMap
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A constant limiting structure tensor is a Lie bracket when it is obtained
from the actual structure equations of C2 approximations with vanishing errors.
No antisymmetry or Jacobi assumption is imposed on the tensors. -/
theorem skew_and_cyclic_jacobi_of_locally_uniform_approximation
    {U : Set P} (hU : IsOpen U)
    {omega : ℕ → P → P →L[ℝ] E} {omegaLim : P → P →L[ℝ] E}
    {B : ℕ → P → E →L[ℝ] E →L[ℝ] E} {BLim : E →L[ℝ] E →L[ℝ] E}
    {r : ℕ → P → P → P → E}
    (homega : ∀ n, ContDiffOn ℝ 2 (omega n) U)
    (homegaLim : TendstoLocallyUniformlyOn omega omegaLim atTop U)
    (hBLim : TendstoLocallyUniformlyOn B (fun _ => BLim) atTop U)
    (hrLim : ∀ u v, TendstoLocallyUniformlyOn (fun n x => r n x u v)
      (fun _ => 0) atTop U)
    (hstructure : ∀ n, ∀ x ∈ U, ∀ u v,
      fderiv ℝ (omega n) x u v - fderiv ℝ (omega n) x v u =
        -(B n x (omega n x u) (omega n x v) + r n x u v))
    {x : P} (hx : x ∈ U) (honto : Function.Surjective (omegaLim x)) :
    (∀ a b, BLim a b = -BLim b a) ∧
      ∀ a b c, BLim (BLim a b) c + BLim (BLim b c) a + BLim (BLim c a) b = 0 := by
  have hc : ContinuousOn omegaLim U :=
    homegaLim.continuousOn (Eventually.of_forall (fun n => (homega n).continuousOn)).frequently
  have hdLim (u v : P) : TendstoLocallyUniformlyOn
      (fun n y => fderiv ℝ (omega n) y u v - fderiv ℝ (omega n) y v u)
      (fun y => -BLim (omegaLim y u) (omegaLim y v)) atTop U := by
    let N : ((E →L[ℝ] E →L[ℝ] E) × (P →L[ℝ] E)) × E → E :=
      fun z => -(z.1.1 (z.1.2 u) (z.1.2 v) + z.2)
    have hN : Continuous N := by unfold N; fun_prop
    have hlim : TendstoLocallyUniformlyOn
        (fun n y => -(B n y (omega n y u) (omega n y v) + r n y u v))
        (fun y => -BLim (omegaLim y u) (omegaLim y v)) atTop U := by
      simpa only [N, add_zero] using
        ((hBLim.prodMk homegaLim).prodMk (hrLim u v)).continuous_comp
          ((continuousOn_const.prodMk hc).prodMk continuousOn_const) hN
    exact hlim.congr (fun n y hy => (hstructure n y hy u v).symm)
  have hskew : ∀ a b, BLim a b = -BLim b a := by
    intro a b
    obtain ⟨u, rfl⟩ := honto a
    obtain ⟨v, rfl⟩ := honto b
    have ht := ((hdLim v u).tendsto_at hx).neg.congr (fun n =>
      neg_sub (fderiv ℝ (omega n) x v u) (fderiv ℝ (omega n) x u v))
    have he := tendsto_nhds_unique ((hdLim u v).tendsto_at hx) ht
    exact neg_injective (by simpa only [neg_neg] using he)
  exact ⟨hskew, BLim.cyclic_jacobi_of_locally_uniform_structure_limit
    hskew hU homega homegaLim hdLim hx honto⟩

end ContinuousLinearMap
