/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceConvergence

/-! # A defect of clause (4) of `CodimTwoBadRowSliceConvergenceStatement`, and a tail sibling

Clause (4) (Theorem 9.31(c), forward) of `CodimTwoBadRowSliceConvergenceStatement E n` asks,
for every strictly monotone `κ` (including `κ = id` and shifts `κ = (· + k)`) and every
`z ∈ ℛ_{-a}`, for `LimitRowPointsConvergeWithin C κ (fun _ => -a) …`. That predicate asks for
slab space-time points `xs m` at time `-a` for **every** index `m`, and the time of a slab point
lies in `Icc shiftStart 0 = Icc (-tolerance⁻¹) 0`. So the statement forces `-a` into the slab of
every row `X (φ k)` as soon as `ℛ_{-a}` is nonempty (`shiftStart_le_of_nonempty`), i.e. every
row along `φ` has `tolerance ≤ a⁻¹` (`tolerance_le_inv_of_nonempty`). The hypotheses only give
`tolerance → 0`, so finitely many early rows may have `tolerance ∈ (a⁻¹, 1)`; Theorem 9.31
cannot supply clause (4) at those indices.

The sibling `CodimTwoBadRowSliceConvergenceTailStatement E n` guards clause (4) with
`∀ k, (X (φ (κ k))).shiftStart ≤ -a`. It still gives the consumer-facing
`CodimTwoBadRowSliceConvergenceAlongStatement E n` (`codimTwoBadRowSliceConvergenceAlong_of_tail`)
by dropping the finitely many rows whose slab misses `-a`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-- **The frozen statement forces `-a` into every slab.** If
`CodimTwoBadRowSliceConvergenceStatement E n` holds and `ℛ_{-a}` is nonempty, then every row
`X (φ k)` has `shiftStart ≤ -a`. -/
theorem CodimTwoBadRowSliceConvergenceStatement.shiftStart_le_of_nonempty {n : ℕ}
    (h : CodimTwoBadRowSliceConvergenceStatement.{u} E n) [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = n) (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ)))
    (hRC : IsBadRowSlabLimit X φ R C) (a : ℝ) (ha : a ∈ Ioo (1 : ℝ) 2)
    (hne : Nonempty (MetricFlow.SliceManifold R.flow (-a) n)) (k : ℕ) :
    (X (φ k)).shiftStart ≤ -a := by
  obtain ⟨L, f, -, -, -, hfwd, -⟩ := h hdim Y X htol φ R C hRC a ha
  obtain ⟨z⟩ := hne
  obtain ⟨xs, hxs, -⟩ := hfwd (fun j => j + k) (strictMono_id.add_const k) z
  have h1 : (X (φ (0 + k))).shiftStart ≤ ((xs 0).time : ℝ) := (xs 0).time.2.1
  rw [(hxs 0).1, zero_add] at h1
  exact h1

/-- **The frozen statement forces `tolerance ≤ a⁻¹` on every row along `φ`.** -/
theorem CodimTwoBadRowSliceConvergenceStatement.tolerance_le_inv_of_nonempty {n : ℕ}
    (h : CodimTwoBadRowSliceConvergenceStatement.{u} E n) [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = n) (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ)))
    (hRC : IsBadRowSlabLimit X φ R C) (a : ℝ) (ha : a ∈ Ioo (1 : ℝ) 2)
    (hne : Nonempty (MetricFlow.SliceManifold R.flow (-a) n)) (k : ℕ) :
    (X (φ k)).tolerance ≤ a⁻¹ := by
  have h1 := h.shiftStart_le_of_nonempty hdim Y X htol φ R C hRC a ha hne k
  have hpos : 0 < (X (φ k)).tolerance := (X (φ k)).tolerance_mem.1
  have h2 : a ≤ (X (φ k)).tolerance⁻¹ := by
    simp only [CodimTwoBadRowGen.shiftStart, splittingStart] at h1
    nlinarith
  exact (le_inv_comm₀ (by linarith [ha.1]) hpos).1 h2

variable (E) in
/-- **Tail sibling of `CodimTwoBadRowSliceConvergenceStatement`.** Identical, except that
clause (4) (Theorem 9.31(c), forward) is asked only along subsequences `κ` all of whose rows
have `-a` in their slab (`shiftStart ≤ -a`); without that, the slab points at time `-a`
required by `LimitRowPointsConvergeWithin` do not exist. -/
def CodimTwoBadRowSliceConvergenceTailStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ)))
      (hRC : IsBadRowSlabLimit X φ R C), ∀ a ∈ Ioo (1 : ℝ) 2,
      haveI := sliceManifold_sigmaCompactSpace hRC.2.1 (-a) n
      ∃ (L : SliceConvergence (fun i => (X i).toLimitRow) φ (-a)
          (MetricFlow.SliceManifold.metric R.flow (-a) n))
        (f : MetricFlow.SliceManifold R.flow (-a) n → ℝ),
        L.FunctionLimit (fun i => (X i).potential ((X i).T - a)) id f ∧
        (∫⁻ z, badRowSliceDensity n a f z
          ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n)
            (MetricFlow.SliceManifold R.flow (-a) n)
            (MetricFlow.SliceManifold.metric R.flow (-a) n)) ≠ ⊤ ∧
        (∀ K' : Set (MetricFlow.SliceManifold R.flow (-a) n), IsCompact K' →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
            ∀ A : Set (MetricFlow.SliceManifold R.flow (-a) n),
              @MeasurableSet _ (borel (MetricFlow.SliceManifold R.flow (-a) n)) A → A ⊆ K' →
              (X (φ i)).sliceMeasure ((X (φ i)).T - a) (L.chart i '' A) ≤
                (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n)
                  (MetricFlow.SliceManifold R.flow (-a) n)
                  (MetricFlow.SliceManifold.metric R.flow (-a) n)).withDensity
                  (badRowSliceDensity n a f) A + ENNReal.ofReal ε) ∧
        (∀ κ : ℕ → ℕ, StrictMono κ → (∀ k, (X (φ (κ k))).shiftStart ≤ -a) → ∀ z,
          LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C κ (fun _ => -a)
            (fun k => L.chart (κ k) z) (sliceManifoldInclusion R.flow (-a) n z)) ∧
        ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (x : ∀ k, (X (φ (κ k))).M)
          (z : MetricFlow.SliceManifold R.flow (-a) n),
          LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C κ (fun _ => -a) x
            (sliceManifoldInclusion R.flow (-a) n z) →
          ∃ zs : ℕ → MetricFlow.SliceManifold R.flow (-a) n, Tendsto zs atTop (𝓝 z) ∧
            ∀ᶠ k in atTop, zs k ∈ L.domain (κ k) ∧ x k = L.chart (κ k) (zs k)

/-- The frozen statement implies its tail sibling (drop the guard). -/
theorem codimTwoBadRowSliceConvergenceTail_of_whole {n : ℕ}
    (h : CodimTwoBadRowSliceConvergenceStatement.{u} E n) :
    CodimTwoBadRowSliceConvergenceTailStatement.{u} E n := by
  intro _ hdim Y X htol φ R C hRC a ha
  obtain ⟨L, f, hf, hv, hd, hfwd, hback⟩ := h hdim Y X htol φ R C hRC a ha
  exact ⟨L, f, hf, hv, hd, fun κ hκ _ z => hfwd κ hκ z, hback⟩

/-- Eventually the slab of a row contains `-a`. -/
theorem eventually_shiftStart_le {n : ℕ} {Y : ℝ} {X : ℕ → CodimTwoBadRowGen.{u} E n Y}
    (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop, (X i).shiftStart ≤ -a := by
  filter_upwards [htol.eventually (gt_mem_nhds (inv_pos.2 ha))] with i hi
  have hpos : 0 < (X i).tolerance := (X i).tolerance_mem.1
  have h2 : a < (X i).tolerance⁻¹ := (lt_inv_comm₀ hpos ha).1 hi
  simp only [CodimTwoBadRowGen.shiftStart, splittingStart]
  nlinarith

/-- **The tail sibling gives the subsequential statement used by the cone-data route**, with
`ψ = (· + N)` past the finitely many rows whose slab misses `-a`. -/
theorem codimTwoBadRowSliceConvergenceAlong_of_tail {n : ℕ}
    (h : CodimTwoBadRowSliceConvergenceTailStatement.{u} E n) :
    CodimTwoBadRowSliceConvergenceAlongStatement.{u} E n := by
  intro _ hdim Y X htol φ R C hRC a ha s hs
  obtain ⟨L, f, hf, hv, -, hfwd, hback⟩ := h hdim Y X htol φ R C hRC a ha
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_shiftStart_le htol (by linarith [ha.1]))
  have hψ : StrictMono (fun i : ℕ => i + N) := strictMono_id.add_const N
  have hχ : StrictMono (s ∘ fun i : ℕ => i + N) := hs.comp hψ
  have hφs : StrictMono (φ ∘ s) := hRC.1.comp hs
  refine ⟨fun i => i + N, hψ, L.subseq hχ, f, hf.comp hχ, hv,
    fun κ hκ z => hfwd (fun k => s (κ k + N)) (hχ.comp hκ) (fun k => hN _ ?_) z,
    fun κ hκ x z hc => hback (fun k => s (κ k + N)) (hχ.comp hκ) x z hc⟩
  exact (Nat.le_add_left N (κ k)).trans (hφs.id_le (κ k + N))

end RicciFlow.Bamler.Structure
