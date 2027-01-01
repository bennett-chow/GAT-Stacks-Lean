/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.CanonicalCovectorJ
import RicciFlow.Geometry.Operator.PhysicalMinimalHodgeForm
import RicciFlow.Geometry.Operator.PhysicalMinimalHodgeRealization

/-! Proposed original family. `ProposedContract` here is the immutable Air realization
statement module, not this packet's proposed-native source file. The statement working
copies will have unique CanonicalMinimalHodgeJ* module names. The public proof leaf will
contain the unconditional geometric/form producers; the exact Air application remains
in its private whole-family proof until that realization supplier is independently accepted.
This file is source-only and has not been elaborated. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.ComplexDifferential.CanonicalMinimalHodgeJOriginal
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
/-- The real structure is induced by the original complex atlas. -/
local instance realManifoldInstance : IsManifold 𝓘(ℝ, E) ∞ M :=
  ComplexManifold.realIsManifold
/-- The original Borel structure is the physical measurable structure. -/
local instance canonicalMeasurableSpace : MeasurableSpace M := borel M
/-- No second measurable structure is selected. -/
local instance canonicalBorelSpace : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Exactly the existing compact smooth alternating one-form core. -/
abbrev Core := compactForms (I := 𝓘(ℝ, E)) (M := M) 1
/-- All previously produced physical form data, without a new carrier or form. -/
def PhysicalData {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (B : CoreMaps g) : Prop :=
  CoreMapIdentities B ∧ NativeClosability B ∧ ClosedFormContract B ∧ NativeGreen B
/-- The previously produced action on the actual native physical covector L². -/
def J0 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) : CovectorL2 g ≃ₗᵢ[ℝ] CovectorL2 g :=
  CanonicalCovectorJ.l2JEquiv g hg.1

/-- The real domain with its actual J action gives literal complex scalar multiplication. -/
def complexScale {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {B : CoreMaps g}
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (c : ℂ) (u : graphDomain B) : graphDomain B :=
  c.re • u + c.im • H u
/-- The Hermitian energy is conjugate-linear in its first argument. No new carrier is defined. -/
def complexEnergy {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (B : CoreMaps g)
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (u v : graphDomain B) : ℂ :=
  (Minimal.energy B u v : ℂ) + Complex.I * (Minimal.energy B (H u) v : ℂ)

/-- Actual J pullback, support and compact Hodge energy. The integral, not its pointwise
(d,delta) integrand, is claimed to be invariant. -/
def CoreContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (C : Core (E := E) (M := M) →ₗ[ℝ] Core (E := E) (M := M)) : Prop :=
  (∀ α x, asCovector (C α).val x =
    (asCovector α.val x).comp (ComplexManifold.canonicalRealTangentJ x)) ∧
  (∀ α, C (C α) = -α) ∧
  (∀ α, closure {x : M | (C α).val x ≠ 0} = closure {x : M | α.val x ≠ 0}) ∧
  (∀ α x, hodgeHeat g (C α).val x =
    (hodgeHeat g α.val x).comp (ComplexManifold.canonicalRealTangentJ x)) ∧
  (∀ α, B.one (C α) = CanonicalCovectorJ.coreJ g (B.one α)) ∧
  (∀ α, oneL2 B (C α) = J0 g hg (oneL2 B α)) ∧
  (∀ α β, Integrable (derivativePair g (C α).val (C β).val)
      (riemannianVolumeMeasure 𝓘(ℝ, E) M g) ∧
    coreEnergy g (C α).val (C β).val = coreEnergy g α.val β.val) ∧
  ∀ α β, ⟪coreInclusion B (C α), coreInclusion B (C β)⟫_ℝ =
    ⟪coreInclusion B α, coreInclusion B β⟫_ℝ

/-- J acts on exactly the closed joint (alpha,dalpha,deltaalpha) graph. -/
def DomainContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (C : Core (E := E) (M := M) →ₗ[ℝ] Core (E := E) (M := M))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) : Prop :=
  (∀ α, H (coreInclusion B α) = coreInclusion B (C α)) ∧
  (∀ u, realize B (H u) = J0 g hg (realize B u)) ∧
  (∀ u, H (H u) = -u) ∧ (∀ u, H.symm u = -H u) ∧
  (∀ u v, Minimal.energy B (H u) (H v) = Minimal.energy B u v) ∧
  (∀ u, ‖(derivatives B (H u)).fst‖ ^ 2 + ‖(derivatives B (H u)).snd‖ ^ 2 =
    ‖(derivatives B u).fst‖ ^ 2 + ‖(derivatives B u).snd‖ ^ 2) ∧
  (∀ x : CovectorL2 g, x ∈ range (realize B) ↔ J0 g hg x ∈ range (realize B)) ∧
  (∀ (α : ℕ → Core (E := E) (M := M)) u,
    Tendsto (fun n => coreInclusion B (α n)) atTop (𝓝 u) →
    Tendsto (fun n => coreInclusion B (C (α n))) atTop (𝓝 (H u))) ∧
  (∀ K : graphDomain B →L[ℝ] graphDomain B,
    (∀ α, K (coreInclusion B α) = coreInclusion B (C α)) →
    K = H.toContinuousLinearEquiv.toContinuousLinearMap) ∧
  (∀ u v, complexEnergy B H (H u) (H v) = complexEnergy B H u v) ∧
  (∀ u v, star (complexEnergy B H u v) = complexEnergy B H v u) ∧
  (∀ u, complexEnergy B H u u = (Minimal.energy B u u : ℂ)) ∧
  (∀ (c : ℂ) u v, complexEnergy B H (complexScale H c u) v =
    star c * complexEnergy B H u v) ∧
  ∀ (c : ℂ) u v, complexEnergy B H u (complexScale H c v) =
    c * complexEnergy B H u v

/-- The same actual a.e. quotient and canonical physical realization preserve the minimal
Hodge range. Frame centers are arbitrary auxiliary coordinates, not geometric premises. -/
def PhysicalContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) : Prop :=
  CanonicalCovectorJOriginal.PhysicalQuotientLaws g (J0 g hg) ∧
  ∀ (c : ℕ → M) (hc : ∀ x : M, ∃ n,
      x ∈ DifferentialGeometry.Geometry.Connection.smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)),
    letI := CanonicalCovectorJ.physicalNormedAddCommGroup g c hc
    letI := CanonicalCovectorJ.physicalNormedSpace g c hc
    let R := CanonicalCovectorJ.physicalRealization g c hc
    let Jq := CanonicalCovectorJ.physicalJ g hg.1 c hc
    (∀ u, R (realize B (H u)) = Jq (R (realize B u))) ∧
    ∀ q, q ∈ range (fun u : graphDomain B => R (realize B u)) ↔
      Jq q ∈ range (fun u : graphDomain B => R (realize B u))

/-- Variational commutation is derived for the literal Air resolvent and graph; no
commutation assumption, extra Ricci bound or operator-core premise occurs. -/
def ResolventApplication (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) : Prop :=
  (∀ W : Minimal.Realization.FormResolvents B,
    Minimal.Realization.VariationalResolvent B W →
    ∀ r f, H (W r f) = W r (J0 g hg f) ∧
      J0 g hg (Minimal.Realization.resolvent B W r f) =
        Minimal.Realization.resolvent B W r (J0 g hg f)) ∧
  ∀ (W : Minimal.Realization.FormResolvents B)
    (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g),
    Minimal.Realization.OperatorContract B W A →
    (∀ x y, (x, y) ∈ A.graph ↔ (J0 g hg x, J0 g hg y) ∈ A.graph) ∧
    ∀ x, x ∈ A.domain ↔ J0 g hg x ∈ A.domain

/-- Whole-rate Euler convergence and the same physical initial trace imply heat
commutation for the actual supplied realization. Its existence remains upstream. -/
def HeatApplication (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) : Prop :=
  ∀ (W : Minimal.Realization.FormResolvents B)
    (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g) (S : BoundedC0Semigroup (CovectorL2 g))
    (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B),
    Minimal.Realization.ResolventContract B W A →
    Minimal.Realization.HeatContract B W A S U →
    (∀ t f, 0 ≤ t → J0 g hg (S t f) = S t (J0 g hg f)) ∧
    ∀ t f, 0 < t → H (U t f) = U t (J0 g hg f)

/-- One shared core, physical L² J and minimal Hodge J throughout the family. -/
def ActionContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (C : Core (E := E) (M := M) →ₗ[ℝ] Core (E := E) (M := M))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) : Prop :=
  CoreContract g hg B C ∧ DomainContract g hg B C H ∧ PhysicalContract g hg B H ∧
    ResolventApplication g hg B H ∧ HeatApplication g hg B H

/-- All admissible physical core dictionaries and the actual produced one are covered. -/
def NativeContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) : Prop :=
  (∀ B : CoreMaps g, PhysicalData B →
    ∃ (C : Core (E := E) (M := M) →ₗ[ℝ] Core (E := E) (M := M))
      (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B), ActionContract g hg B C H) ∧
  ∃ (B : CoreMaps g) (C : Core (E := E) (M := M) →ₗ[ℝ] Core (E := E) (M := M))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B), PhysicalData B ∧ ActionContract g hg B C H

/-- This is explicitly conditional on Air's full realization producer, whose proof
is not supplied by this SOURCE packet. All actual witnesses are shared. -/
def ConditionalRealization (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) : Prop :=
  Minimal.Realization.NativeFromGraph g →
  ∃ (B : CoreMaps g) (C : Core (E := E) (M := M) →ₗ[ℝ] Core (E := E) (M := M))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    (W : Minimal.Realization.FormResolvents B) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (S : BoundedC0Semigroup (CovectorL2 g))
    (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B),
    PhysicalData B ∧ ActionContract g hg B C H ∧
    Minimal.Realization.OperatorContract B W A ∧
    Minimal.Realization.ResolventContract B W A ∧
    Minimal.Realization.HeatContract B W A S U ∧
    (∀ r f, H (W r f) = W r (J0 g hg f)) ∧
    (∀ x y, (x, y) ∈ A.graph ↔ (J0 g hg x, J0 g hg y) ∈ A.graph) ∧
    (∀ t f, 0 ≤ t → J0 g hg (S t f) = S t (J0 g hg f)) ∧
    ∀ t f, 0 < t → H (U t f) = U t (J0 g hg f)

/-- Every original manifold dictionary and both full conclusions are quantified. -/
def GeometricFamily : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M],
    letI : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
    ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : CanonicalCovectorJOriginal.IsKahler g),
      NativeContract g hg ∧ ConditionalRealization g hg
end DifferentialGeometry.ComplexDifferential.CanonicalMinimalHodgeJOriginal
