/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.NormalizedCounterexample

/-!
# Uniform normalized entropy regularity in a fixed manifold model

The positive constant precedes the original manifold, flow, time domain,
pole and actual kernel. Its existence follows by choosing a genuine
counterexample sequence if no such constant exists.

This is the normalized quantifier step in Bamler I Theorem 10.2,
arXiv:2008.07093v3. The model and manifold universe are fixed here.
Transport to arbitrary models of the same dimension, disconnected
manifolds, and arbitrary physical times and scales are separate obligations.
-/

set_option autoImplicit false
noncomputable section

open Set Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

universe u uE uH

namespace RicciFlow.Bamler.Regularity

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle

/-- A single positive scale works for all actual compact connected
original sources in the fixed model. Entropy is computed with the same
full original kernel, and the radius is the original two-sided radius.
No selected sequence, geometric bound or limiting object is supplied. -/
theorem exists_normalized_entropy_regularity_scale :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (D : RealTimeInterval) (F : PointedFlowData.{u, uE, uH} I D)
        [CompactSpace F.M] [ConnectedSpace F.M],
        OrdConnected D.carrier →
        interior D.carrier ⊆ D.regular →
        RicciFlow.Geometry.Flow.IsRicciFlowOn F.S.base.metric D.carrier →
        Icc (0 : ℝ) 1 ⊆ D.carrier →
        ∀ K : KernelFunction F.M,
          IsEvolvingHeatKernelOn F.S.base.metric D.carrier K →
          -ε ≤ pointedNashEntropy F.S.base.metric K 0 1 F.basepoint →
          ENNReal.ofReal ε ≤ curvatureRadius F.S F.basepoint 1 := by
  classical
  by_contra h
  push Not at h
  have hcounter (i : ℕ) := h (1 / (8 * ((i : ℝ) + 1) ^ 2)) (by positivity)
  choose D F hcompact hconnected hinterval hregular hflow hcarrier K hK hN hradius
    using hcounter
  let : ∀ i, CompactSpace (F i).M := hcompact
  let : ∀ i, ConnectedSpace (F i).M := hconnected
  exact not_original_entropy_counterexample_sequence
    D F hinterval hregular hflow hcarrier K hK hN hradius

end RicciFlow.Bamler.Regularity
