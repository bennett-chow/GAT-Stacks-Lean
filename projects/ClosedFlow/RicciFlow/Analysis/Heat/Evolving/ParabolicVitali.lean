/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ParabolicBall
import RicciFlow.Analysis.Heat.Evolving.TransportContinuity
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! # Actual P-star Borel sets and charged Vitali summation

The actual kernel's full spacetime balls
are proved Borel, then native overlap/contraction and Mathlib's Vitali theorem
produce the fivefold cover. Positive disjoint charges give countability.
Neither the center set nor its projected image is assumed measurable.
The local projection/charge bound remains an explicit mathematical input;
this does not assume the global covering or projected small-image conclusion.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual P-star set is Borel on full physical spacetime, including
both closed time faces and the initial Dirac face of the moving pole. -/
theorem measurableSet_kernelParabolicNeighborhood
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (x : M × ℝ) (A Tm Tp : ℝ≥0) :
    MeasurableSet (kernelParabolicNeighborhood hK x A Tm Tp) := by
  let _ : SecondCountableTopology H := I.secondCountableTopology
  let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  by_cases has : a ≤ x.2 - Tm
  · by_cases hxb : x.2 ≤ b
    · let s := x.2 - Tm
      let F := fun q : M × Icc s b =>
        conjugateKernelDistance g K hK has (sub_le_self _ Tm.coe_nonneg) hxb
          q.2.2.1 q.2.2.2 x.1 q.1
      let C := {q : M × Icc s b | F q < A ∧ (q.2 : ℝ) ≤ x.2 + Tp}
      let j : M × Icc s b → M × ℝ := fun q => (q.1, q.2.1)
      have hF : Continuous F := hK.continuous_conjugateKernelDistance has
        (sub_le_self _ Tm.coe_nonneg) hxb x.1
      have hC : MeasurableSet C :=
        (isOpen_lt hF continuous_const).measurableSet.inter
          (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).measurableSet
      have hj : MeasurableEmbedding j :=
        MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe measurableSet_Icc)
      have he : kernelParabolicNeighborhood hK x A Tm Tp = j '' C := by
        ext y
        constructor
        · rintro ⟨_, _, hy, hyb, htop, hcost⟩
          exact ⟨(y.1, ⟨y.2, hy, hyb⟩), ⟨hcost, htop⟩, rfl⟩
        · rintro ⟨⟨y, t⟩, ⟨hcost, htop⟩, rfl⟩
          exact ⟨has, hxb, t.2.1, t.2.2, htop, hcost⟩
      rw [he]
      exact hj.measurableSet_image.mpr hC
    · have he : kernelParabolicNeighborhood hK x A Tm Tp = ∅ := by
        ext y
        simp [kernelParabolicNeighborhood, hxb]
      rw [he]
      exact MeasurableSet.empty
  · have he : kernelParabolicNeighborhood hK x A Tm Tp = ∅ := by
      ext y
      simp [kernelParabolicNeighborhood, has]
    rw [he]
    exact MeasurableSet.empty

/-- Actual full spacetime P-star balls are Borel; no neighborhood
measurability provider is required by the covering theorem below. -/
theorem measurableSet_kernelParabolicBall
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (x : M × ℝ) (r : ℝ≥0) :
    MeasurableSet (kernelParabolicBall hK x r) :=
  measurableSet_kernelParabolicNeighborhood hK x r (r ^ 2) (r ^ 2)

variable [I.Boundaryless]

/-- Charged Vitali summation on the original actual P-star balls. Local
positive charges and projection bounds imply the global outer-measure bound.
There is no measurability assumption on S, Phi, or the projected image. -/
theorem measure_image_le_of_actual_kernelParabolicBall_charges
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ t ∈ Ioo a b, ∀ (p : M) (v : TangentSpace I p),
      -2 * ricciTensor (g t) p v v ≤ deriv (fun s => (g s).inner p v v) t)
    {Y : Type*} [MeasurableSpace Y] (μ : Measure (M × ℝ)) [IsFiniteMeasure μ]
    (ν : Measure Y) (Φ : M × ℝ → Y) (S : Set (M × ℝ))
    (r : M × ℝ → ℝ≥0) (R : ℝ≥0) (C : ℝ≥0)
    (hr : ∀ x ∈ S, 0 < r x) (hR : ∀ x ∈ S, r x ≤ R)
    (htop : ∀ x ∈ S, x.2 ≤ b)
    (hadmit : ∀ x ∈ S, a ≤ x.2 - ((5 * r x) ^ 2 : ℝ≥0))
    (hpos : ∀ x ∈ S, 0 < μ (kernelParabolicBall hK x (r x)))
    (hcharge : ∀ x ∈ S, ν (Φ '' kernelParabolicBall hK x (5 * r x)) ≤
      (C : ℝ≥0∞) * μ (kernelParabolicBall hK x (r x))) :
    ν (Φ '' S) ≤ (C : ℝ≥0∞) * μ univ := by
  classical
  let B := fun x : M × ℝ => kernelParabolicBall hK x (r x)
  let E := fun x : M × ℝ => kernelParabolicBall hK x (5 * r x)
  have hself (x : M × ℝ) (hx : x ∈ S) : x ∈ B x := by
    have hs : r x ^ 2 ≤ (5 * r x) ^ 2 := by nlinarith only [sq_nonneg (r x)]
    exact mem_kernelParabolicBall_self hK x (r x) (htop x hx)
      ((hadmit x hx).trans (sub_le_sub_left (by exact_mod_cast hs) x.2)) (hr x hx)
  obtain ⟨u, huS, hudisj, hcover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    B S (fun x => (r x : ℝ)) 2 (by norm_num)
    (fun x _ => (r x).coe_nonneg) R (fun x hx => by exact_mod_cast hR x hx)
    (fun x hx => ⟨x, hself x hx⟩)
  have hpair : Pairwise (fun x y : u => Disjoint (B x) (B y)) := by
    intro x y hxy
    exact hudisj x.2 y.2 (Subtype.coe_ne_coe.mpr hxy)
  have hcount := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ)
    (fun x : u => measurableSet_kernelParabolicBall hK x (r x)) hpair
  have hall : {x : u | 0 < μ (B x)} = univ := by
    ext x
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact hpos x (huS x.2)
  rw [hall] at hcount
  let _ : Countable u := Set.countable_univ_iff.mp hcount
  have huCount : u.Countable := Set.countable_coe_iff.mp inferInstance
  have hcontain (x : M × ℝ) (z : M × ℝ) (hz : z ∈ u)
      (hinter : (B x ∩ B z).Nonempty) (hratio : (r x : ℝ) ≤ 2 * (r z : ℝ)) :
      B x ⊆ E z := by
    have hradReal : 2 * (r x : ℝ) + (r z : ℝ) ≤ 5 * (r z : ℝ) := by linarith only [hratio]
    have hrad : 2 * r x + r z ≤ 5 * r z := by exact_mod_cast hradReal
    have hmid : a ≤ z.2 - ((2 * r x + r z) ^ 2 : ℝ≥0) :=
      (hadmit z (huS hz)).trans (sub_le_sub_left
        (by exact_mod_cast (pow_le_pow_left₀ (by positivity) hrad 2)) z.2)
    exact (kernelParabolicBall_subset_of_overlap hK hg hSR x z (r x) (r z) hmid hinter).trans
      (kernelParabolicBall_mono hK hg hSR z hrad (hadmit z (huS hz)))
  have hproject : Φ '' S ⊆ ⋃ z : u, Φ '' E z := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨z, hzu, hinter, hratio⟩ := hcover x hx
    exact mem_iUnion.mpr ⟨⟨z, hzu⟩, mem_image_of_mem Φ
      (hcontain x z hzu hinter hratio (hself x hx))⟩
  calc
    ν (Φ '' S) ≤ ν (⋃ z : u, Φ '' E z) := measure_mono hproject
    _ ≤ ∑' z : u, ν (Φ '' E z) := measure_iUnion_le _
    _ ≤ ∑' z : u, (C : ℝ≥0∞) * μ (B z) :=
      ENNReal.tsum_le_tsum (fun z => hcharge z (huS z.2))
    _ = (C : ℝ≥0∞) * ∑' z : u, μ (B z) := ENNReal.tsum_mul_left
    _ = (C : ℝ≥0∞) * μ (⋃ z ∈ u, B z) := by
      rw [measure_biUnion huCount hudisj (fun z _ => measurableSet_kernelParabolicBall hK z (r z))]
    _ ≤ (C : ℝ≥0∞) * μ univ := mul_le_mul_right (measure_mono (subset_univ _)) _
end RicciFlow.Analysis.Heat.Evolving
