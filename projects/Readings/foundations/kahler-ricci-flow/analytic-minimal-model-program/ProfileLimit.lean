/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ExactProfiles
import RicciFlow.Analysis.Elliptic.ConvergentGrids

/-! # Constructing parameter profiles with the prescribed central limit -/

open Real Set Filter
open scoped Topology

namespace MeasureTheory.RegularMassChart

variable {X Y I E : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] {n : ℕ} {C : RegularMassChart X Y n}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : X → Matrix (Fin n) (Fin n) ℂ} {A : ℝ → I → LeviMean Y}
  {P : ℝ → Set (X → ℝ)} {m : ℝ → (X → ℝ) → Measure X} {τ μ : Measure X}
  {R : X → ℝ} {b : ℝ}

variable [BorelSpace X] [SigmaCompactSpace X] [CompactSpace Y] [T2Space Y] [BorelSpace Y]
  [μ.IsOpenPosMeasure] [FiniteDimensional ℝ E] [T2Space X]
  [TopologicalSpace.PseudoMetrizableSpace X] [SigmaFinite τ]
  {T d : ℝ} {g : X → ℝ → ℝ}
  {K : Type*} [TopologicalSpace K] [CompactSpace K] {q : X → K} {ψ : X → ℝ}
  {ρ : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ρ] {M : ℝ}
  {F D : ℝ × X → ℝ} {N : ℕ → ℕ} {t : ℕ → ℕ → ℝ}

/-- On partitions ending at a fixed positive time, construct the
profiles and identify their central values with the scalar nodes.
Only the central datum needs the two trace arguments. -/
theorem HasInteriorSteps.profile_limit (data : C.HasInteriorSteps B b E A τ μ R P m)
    (classes : Convex ℝ {p : ℝ × (X → ℝ) | p.1 ∈ Icc 0 T ∧ p.2 ∈ P p.1})
    (flat : ∀ t ∈ Ioc 0 T, (0 : X → ℝ) ∈ P t) (hd : 0 ≤ d)
    (initial : ∀ s ∈ Icc (-d) d, Measurable (fun x => g x s) ∧ (fun x => g x s) ∈ P 0)
    (flow : C.HasAffineStart B b R q (fun x => g x 0) F D ψ M)
    (bars : HasClassBarriers μ n (fun x => g x 0) T P m)
    (ac : ρ ≪ μ) (means : HasCorrectedMeans
      (comap Prod.fst (𝓝[>] (0 : ℝ)) ⊓ 𝓟 {p : ℝ × (X → ℝ) | p.2 ∈ P p.1}) q ρ
      (fun p _ => p.2))
    (ht : 0 < T) (stop : T < b) (zero : ∀ i, t i 0 = 0) (last : ∀ i, t i (N i) = T)
    (inc : ∀ i j, j < N i → t i j < t i (j + 1))
    (mesh : ∀ h : ℝ, 0 < h → ∀ᶠ i in atTop, ∀ j < N i, t i (j + 1) - t i j < h) :
    ∃ u : ℕ → X → ℝ → ℝ, (∀ i, IsProfileMesh Y n d g (u i)) ∧
      (∀ i, ∀ s ∈ Icc (-d) d, ∃ v, IsImplicitGrid μ (fun x => g x s) T P m (N i) (t i) v ∧
        v (N i) = (fun x => u i x s)) ∧
      ∀ S : Set X, IsCompact S →
        TendstoUniformlyOn (fun i x => u i x 0) (fun x => F (T, x)) atTop S := by
  obtain ⟨v, scalar, approx⟩ := data.convergent_grids flow bars ac means stop zero
    (fun i => (last i).le) inc mesh
  choose U hU using fun i => data.profiles classes flat initial ht stop (zero i) (last i).le (inc i)
  refine ⟨fun i => U i (N i), fun i => (hU i).1,
    fun i s hs => ⟨_, ((hU i).2 s hs).1, rfl⟩, ?_⟩
  intro S hs
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [approx S hs T _ ht (half_pos he)] with i hi
  have central := ((hU i).2 0 ⟨neg_nonpos.mpr hd, hd⟩).1
  have eq := (scalar i).2 _ central (mem_Iic.mpr le_rfl)
  intro x hx
  have close := hi _ le_rfl (last i).ge x hx
  rw [last i] at close
  rw [dist_comm, Real.dist_eq]
  exact (congrArg (fun f : X → ℝ => |f x - F (T, x)|) eq).trans_le close
    |>.trans_lt (half_lt_self he)

end MeasureTheory.RegularMassChart
