/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors (Codex-assisted)
-/
import DifferentialGeometry.Topology.PiecewiseLinear.Moise352Producer

/-!
# Fine approximation and stabilization

After the escape example three results isolate the topological and metric arguments of the
exhaustion proof. The PL result uses Ziyang Qin's PL theorem via its own proof.
The last estimate concerns smoothing a seam in a surface of directions.

Lean 4.35.0-rc3, DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342.
-/

open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RicciFlow.Topology.StableApproximation

universe u

-- BEGIN READER escaping_preimage
/-- In the real-line example each increasing map is continued with slope one
to the right of n. The unique preimage of one eventually leaves every
bounded interval, even though the maps can stabilize on compact sets. -/
theorem escaping_preimage (p : ℕ → ℝ → ℝ) (mono : ∀ n, StrictMono (p n))
    (tail : ∀ (n : ℕ) (x : ℝ), (n : ℝ) ≤ x →
      p n x = (n : ℝ) / (n + 1) + (x - n)) :
    (∀ (n : ℕ) (x : ℝ), p n x = 1 ↔ x = (n : ℝ) + 1 / (n + 1)) ∧
    Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1 / (n + 1)) Filter.atTop Filter.atTop := by
  constructor
  · intro n x
    have v : p n ((n : ℝ) + 1 / (n + 1)) = 1 := by
      rw [tail n ((n : ℝ) + 1 / (n + 1)) (le_add_of_nonneg_right (by positivity))]
      field_simp
      ring
    exact ⟨fun h => (mono n).injective (h.trans v.symm), fun h => h.symm ▸ v⟩
  · apply Filter.tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro n
    exact le_add_of_nonneg_right (by positivity)
-- END READER escaping_preimage

-- BEGIN READER protect_preimages
/-- A compact part of the target stays covered from inside the chosen source
region after any sufficiently small change of the homeomorphism. -/
theorem protect_preimages {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    (g : X ≃ₜ Y) {B : Set X} {L : Set Y} (hL : IsCompact L)
    (h : ∀ y ∈ L, g.symm y ∈ interior B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : X ≃ₜ Y, (∀ x, dist (g x) (f x) < δ) →
      ∀ y ∈ L, f.symm y ∈ interior B := by
  have sub : L ⊆ g.symm ⁻¹' interior B := fun y hy => h y hy
  obtain ⟨δ, hδ, hsub⟩ := hL.exists_thickening_subset_open
    (isOpen_interior.preimage g.symm.continuous) sub
  refine ⟨δ, hδ, fun f hf y hy => ?_⟩
  have near : g (f.symm y) ∈ Metric.thickening δ L := by
    exact Metric.mem_thickening_iff.mpr ⟨y, hy, by simpa using hf (f.symm y)⟩
  have mem : g.symm (g (f.symm y)) ∈ interior B := hsub near
  simpa using mem
-- END READER protect_preimages

-- BEGIN READER stable_homeomorphism
/-- Stabilization on neighborhoods gives a local homeomorphism. To obtain
a homeomorphism onto the whole target, require each value to have a preimage
in a region already fixed. The protected sets need not be nested. -/
theorem stable_homeomorphism {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : ℕ → X ≃ₜ Y) (B : ℕ → Set X)
    (fixed : ∀ n m, n ≤ m → EqOn (g m) (g n) (B n))
    (source : ∀ x, ∃ n, x ∈ interior (B n))
    (target : ∀ y, ∃ n, (g n).symm y ∈ B n) :
    ∃ F : X ≃ₜ Y, ∀ n, EqOn F (g n) (B n) := by
  classical
  choose i hi using source
  let f : X → Y := fun x => g (i x) x
  have agree (n : ℕ) : EqOn f (g n) (B n) := by
    intro x hx
    have h₁ := fixed (i x) (max (i x) n) (le_max_left _ _) (interior_subset (hi x))
    have h₂ := fixed n (max (i x) n) (le_max_right _ _) hx
    exact h₁.symm.trans h₂
  have inj : Function.Injective f := by
    intro x z heq
    let n := max (i x) (i z)
    apply (g n).injective
    exact (fixed (i x) n (le_max_left _ _) (interior_subset (hi x))).trans
      (heq.trans (fixed (i z) n (le_max_right _ _) (interior_subset (hi z))).symm)
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨n, hn⟩ := target y
    exact ⟨(g n).symm y, (agree n hn).trans ((g n).apply_symm_apply y)⟩
  have cont : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    apply (g (i x)).continuous.continuousAt.congr
    filter_upwards [isOpen_interior.mem_nhds (hi x)] with z hz
    exact (agree (i x) (interior_subset hz)).symm
  have op : IsOpenMap f := by
    intro V hV
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    have ho := (g (i x)).isOpenMap (V ∩ interior (B (i x))) (hV.inter isOpen_interior)
    have mem : f x ∈ (g (i x)) '' (V ∩ interior (B (i x))) :=
      ⟨x, ⟨hx, hi x⟩, rfl⟩
    refine Filter.mem_of_superset (ho.mem_nhds mem) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz.1, agree (i x) (interior_subset hz.2)⟩
  exact ⟨(Equiv.ofBijective f ⟨inj, surj⟩).toHomeomorphOfContinuousOpen cont op, agree⟩
-- END READER stable_homeomorphism

-- BEGIN READER error_budget
/-- A finite stage already determines the final value at each point.
A geometric budget gives a strict bound even if the stage depends on the point. -/
theorem error_budget {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    (g : ℕ → X ≃ₜ Y) (F : X ≃ₜ Y) (ε : X → ℝ) (pos : ∀ x, 0 < ε x)
    (stable : ∀ x, ∃ n, F x = g n x)
    (small : ∀ n x, dist (g n x) (g (n + 1) x) ≤ ε x / 2 ^ (n + 2)) :
    ∀ x, dist (g 0 x) (F x) < ε x := by
  intro x
  obtain ⟨n, hn⟩ := stable x
  have bound (k : ℕ) :
      dist (g 0 x) (g k x) + ε x / 2 ^ (k + 1) ≤ ε x / 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have split : ε x / 2 ^ (k + 2) * 2 = ε x / 2 ^ (k + 1) := by
        rw [pow_succ (2 : ℝ) (k + 1)]
        field_simp
      linarith [dist_triangle (g 0 x) (g k x) (g (k + 1) x), small k x]
  rw [hn]
  have tail : 0 < ε x / 2 ^ (n + 1) := div_pos (pos x) (by positivity)
  linarith [bound n, pos x]
-- END READER error_budget

-- BEGIN READER fine_embedding
/-- Fine PL approximation with the same image. In addition to the requested
error, the motion is less than half the distance to every point outside that image. -/
theorem fine_embedding {M N : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [MetricSpace N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [HasGroupoid M (plGroupoid 3)] [HasGroupoid N (plGroupoid 3)]
    {U : Set M} (hU : IsOpen U) {h : M → N} (hh : IsEmbedding (U.domRestrict h))
    (ε : M → ℝ) (hc : ContinuousOn ε U) (hp : ∀ x ∈ U, 0 < ε x) :
    ∃ f : M → N, IsPLHomeomorphInto 3 f U ∧ f '' U = h '' U ∧
      ∀ x ∈ U, dist (f x) (h x) < ε x ∧
        ∀ p ∉ h '' U, 2 * dist (f x) (h x) < dist (h x) p := by
  classical
  have ch : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have inj : InjOn h U := by
    intro x hx z hz e
    exact congrArg Subtype.val (hh.injective (show (U.domRestrict h) ⟨x, hx⟩ =
      (U.domRestrict h) ⟨z, hz⟩ from e))
  have op : IsOpen (h '' U) :=
    DifferentialGeometry.Topology.isOpen_image_of_continuousOn_injOn
      (E := EuclideanSpace ℝ (Fin 3)) hU ch inj
  let C := (h '' U)ᶜ
  by_cases hn : C.Nonempty
  · let δ := fun x => min (ε x) (Metric.infDist (h x) C / 2)
    have cd : ContinuousOn δ U := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hc.domRestrict.min
        (((Metric.continuous_infDist_pt (s := C)).comp hh.continuous).div_const 2)
    have pd (x : M) (hx : x ∈ U) : 0 < δ x := by
      have out : h x ∉ C := notMem_compl_iff.mpr (mem_image_of_mem h hx)
      exact lt_min (hp x hx) (half_pos ((op.isClosed_compl.notMem_iff_infDist_pos hn).mp out))
    obtain ⟨f, pl, im, d⟩ := exists_plh_approx_of_isOpen moise352 hU hh δ cd pd
    refine ⟨f, pl, im, fun x hx => ⟨(lt_min_iff.mp (d x hx)).1, fun p hpc => ?_⟩⟩
    have le : Metric.infDist (h x) C ≤ dist (h x) p := Metric.infDist_le_dist_of_mem hpc
    linarith [(lt_min_iff.mp (d x hx)).2]
  · obtain ⟨f, pl, im, d⟩ := exists_plh_approx_of_isOpen moise352 hU hh ε hc hp
    exact ⟨f, pl, im, fun x hx => ⟨d x hx, fun p hpc => (hn ⟨p, hpc⟩).elim⟩⟩
-- END READER fine_embedding

-- BEGIN READER seam_jacobian
/-- Lower bound for the Jacobian after rounding one seam, once the uniform
estimates for the four partial derivatives are available. -/
theorem seam_jacobian {a b c d m B : ℝ} (hm : 0 < m) (ha : m ≤ a) (hd : m ≤ d)
    (hb : |b| ≤ B) (hc : B * |c| ≤ m ^ 2 / 2) :
    0 < m ^ 2 / 2 ∧ m ^ 2 / 2 ≤ a * d - b * c := by
  have cross := (le_abs_self (b * c)).trans
    ((abs_mul b c).le.trans ((mul_le_mul_of_nonneg_right hb (abs_nonneg c)).trans hc))
  have diag := mul_le_mul ha hd hm.le (hm.le.trans ha)
  exact ⟨by positivity, by nlinarith⟩
-- END READER seam_jacobian

end RicciFlow.Topology.StableApproximation
