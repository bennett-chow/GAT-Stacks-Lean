/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSlicePointKernelChildren

/-! # `RowSlicePointKernelLimitStatementGen'` over its two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`
(l.5742–5856, points of `ℛ` reached within `C` at l.5810); Bamler II, arXiv v2
`synthflow31-arxiv-2.tex`, `Thm_compactness_sequence_pts` (l.4050) and `Thm_conv_parab_nbhd`
(l.6202).

`rowSlicePointKernelLimitGen'_of_children` proves the frozen
`RowSlicePointKernelLimitStatementGen'` from

* `LimitPointRegularGen'` (a): the good row points subconverge within `C` to a point of
  `ℛ_{-a}`. **This step is not stated in the paper** (l.5810 goes from a point of `ℛ` to row
  points, not back);
* `KernelConvergenceGen'` (b): along that subsequence, the kernel limit `μ` is the kernel of
  the limit point.

The proof passes the kernel convergence to the subsequence of (a) and identifies the points of
(a) with the given space-time points (same time, same underlying point). The regularity of the
limit point is not used here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two space-time points of a kernel-slab pair with the same time and the same underlying
point of the row are equal. -/
theorem ClosedUnitRicciSource.kernelSlabPair_spaceTime_ext [NeZero (Module.finrank ℝ E)]
    (X : ClosedUnitRicciSource.{u} E) (h : X.HasRegularKernelSlab)
    {y z : (X.kernelSlabPair h).flow.SpaceTime} (ht : (y.time : ℝ) = z.time)
    (hp : y.point.val = z.point.val) : y = z := by
  obtain ⟨⟨ty, hty⟩, ⟨py, hpy⟩⟩ := y
  obtain ⟨⟨tz, htz⟩, ⟨pz, hpz⟩⟩ := z
  dsimp only at ht hp
  subst ht hp
  rfl

/-- **`RowSlicePointKernelLimitStatementGen'` over its two children.** Child (a) gives a
further subsequence `σ'` and a point `p` with the good points converging to `p` within `C`;
the kernel convergence passes to `σ ∘ σ'`, and child (b) identifies `μ` with the kernel of
`p`. -/
theorem rowSlicePointKernelLimitGen'_of_children {n k Δ : ℕ}
    (hA : LimitPointRegularGen'.{u} E n k Δ) (hB : KernelConvergenceGen'.{u} E n k Δ) :
    RowSlicePointKernelLimitStatementGen'.{u} E n k Δ := by
  intro hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a
    ha hlim σ hσ ρ hρ G xs hxt hxρ hxG ha' μ _ hμ
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨σ', hσ', p, -, xs', hxs', hpc⟩ := hA hdim hn hWA A X δ y hrows htime hself φ hφ R hR
    hfc hRb hR0 C hCc hCs hconv t hage a ha hlim σ hσ ρ hρ G (fun m => (xs m).point.val) hxρ
    hxG
  have hxs : xs' = fun m => xs (σ' m) := funext fun m =>
    ClosedUnitRicciSource.kernelSlabPair_spaceTime_ext _ _
      (by rw [(hxs' m).1, hxt (σ' m)]) (hxs' m).2
  subst hxs
  have hμ' := conjugateFlowConvergesWithinOnCompacts_reindex_congr
    (P := rowSlabFamily X hrows.hasRegularKernelSlab φ R) (C := C)
    (f := fun o => (o.map σ').map σ) (g := Option.map fun m => σ (σ' m))
    (funext fun o => by cases o <;> rfl)
    (S' := fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R
        (o.map fun m => σ (σ' m))).times ∩
      Iio (o.elim (-a) fun m => ((xs (σ' m)).time : ℝ)))
    (hS' := fun _ => inter_subset_left) (funext fun o => by cases o <;> rfl)
    (μ' := fun o => match o with
      | none => μ
      | some m => MetricFlow.kernelFlowFrom _ (xs (σ' m)).time (xs (σ' m)).point
          inter_subset_left fun _ hs => hs.2.le)
    (fun o => by cases o <;> exact HEq.rfl)
    (fun a' b' hab => (hμ a' b' hab).comp_strictMono hσ')
  exact hB hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage
    a ha hlim (fun m => σ (σ' m)) (hσ.comp hσ') (fun m => xs (σ' m)) (fun m => hxt (σ' m)) ha'
    μ hμ' p hpc

end RicciFlow.Bamler.Structure
