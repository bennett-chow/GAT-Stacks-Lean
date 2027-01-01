/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.EquiLipschitzDenseExtension
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-! # A single global height on a measured tangent slice

McShane extension into a common slice correspondence and a countable diagonal
produce one height on the entire limit slice. Every convergent sequence of
stage points has the same limit value. In particular this tracks the additive
constants in different Cheeger–Gromov charts, and applies across exceptional
points without requiring regularity or properness of a slice.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped Topology NNReal
namespace BryantBlueprint.SphericalEnd

/-- Compactness of pointed, uniformly Lipschitz real functions on isometrically
embedded slices, in the topology of converging points in the correspondence. -/
theorem exists_limit_of_lipschitz_heights {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    {Y Z : Type*} [MetricSpace Y] [TopologicalSpace.SeparableSpace Y] [MetricSpace Z]
    (e : ∀ n, X n → Z) (he : ∀ n, Isometry (e n)) (j : Y → Z) (hj : Isometry j)
    {L : ℝ≥0} (f : ∀ n, X n → ℝ) (hf : ∀ n, LipschitzWith L (f n))
    (p : ∀ n, X n) (hp : ∀ n, f n (p n) = 0) (q : Y)
    (hpq : Tendsto (fun n => e n (p n)) atTop (𝓝 (j q))) :
    ∃ (σ : ℕ → ℕ) (u : Y → ℝ), StrictMono σ ∧ LipschitzWith L u ∧ u q = 0 ∧
      ∀ (y : Y) (x : ∀ n, X (σ n)), Tendsto (fun n => e (σ n) (x n)) atTop (𝓝 (j y)) →
        Tendsto (fun n => f (σ n) (x n)) atTop (𝓝 (u y)) := by
  classical
  let (n : ℕ) : Nonempty (X n) := ⟨p n⟩
  let : Nonempty Y := ⟨q⟩
  have hi (n : ℕ) (x : X n) : invFun (e n) (e n x) = x := leftInverse_invFun (he n).injective x
  let a n := f n ∘ invFun (e n)
  have ha (n : ℕ) : LipschitzOnWith L (a n) (range (e n)) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩
    simpa only [a,comp_apply,hi,(he n).dist_eq] using
      (hf n).dist_le_mul v w
  choose F hF hFe using fun n => (ha n).extend_real
  have hval (n : ℕ) (x : X n) : F n (e n x) = f n x := by
    simpa only [a,comp_apply,hi] using (hFe n (mem_range_self x)).symm
  let d := TopologicalSpace.denseSeq Y
  have hB (k : ℕ) : ∃ b : ℝ, ∀ n, |F n (j (d k))| ≤ b := by
    have hd := (tendsto_const_nhds (x := j (d k))).dist hpq
    obtain ⟨B,hB⟩ := hd.bddAbove_range
    refine ⟨L * B,fun n => ?_⟩
    have h := (hF n).dist_le_mul (j (d k)) (e n (p n))
    rw [hval,hp,Real.dist_eq,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hB (mem_range_self n)) L.coe_nonneg)
  choose b hb using hB
  let z (n k : ℕ) : Icc (-(b k)) (b k) := ⟨_,abs_le.mp (hb k n)⟩
  obtain ⟨v,_,σ,hσ,hv⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (z n))
  have hC (y : Y) (hy : y ∈ range d) : CauchySeq fun n => F (σ n) (j y) := by
    obtain ⟨k,rfl⟩ := hy
    exact ((continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.mp hv k)).cauchySeq
  obtain ⟨u,hu,hpt,_⟩ :=
    RicciFlow.Topology.LipschitzWith.exists_tendstoUniformlyOn_of_cauchySeq_dense
    (fun n => (hF (σ n)).comp hj.lipschitzWith) (TopologicalSpace.denseRange_denseSeq Y) hC
  have hm (y : Y) (x : ∀ n, X (σ n)) (hx : Tendsto (fun n => e (σ n) (x n)) atTop (𝓝 (j y))) :
      Tendsto (fun n => f (σ n) (x n)) atTop (𝓝 (u y)) := by
    have hd := tendsto_iff_dist_tendsto_zero.mp hx
    have hclose : Tendsto (fun n => dist (f (σ n) (x n)) (F (σ n) (j y))) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        (show Tendsto (fun n => (L : ℝ) * dist (e (σ n) (x n)) (j y)) atTop (𝓝 0) by
          simpa only [mul_zero] using hd.const_mul (L : ℝ))
      rw [← hval]
      exact (hF (σ n)).dist_le_mul _ _
    apply tendsto_of_tendsto_of_dist (hpt y)
    exact hclose.congr fun n => dist_comm _ _
  have hz := hm q (fun n => p (σ n)) (hpq.comp hσ.tendsto_atTop)
  refine ⟨σ,u,hσ,by simpa only [mul_one] using hu,?_,hm⟩
  exact tendsto_nhds_unique hz (by simpa only [hp] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))

end BryantBlueprint.SphericalEnd
