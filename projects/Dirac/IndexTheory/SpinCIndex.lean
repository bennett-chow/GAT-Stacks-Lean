import IndexTheory.SpinCIndex.DiracDeRhamIndex4
import IndexTheory.SpinCIndex.DiracConnectionIndependence4
import IndexTheory.SpinCIndex.DiracIndex4
import IndexTheory.SpinCIndex.HermitianConnectionTrace
import IndexTheory.SpinCIndex.ComplexHeatCenter
import IndexTheory.SpinCIndex.ComplexColumnLaplacian
import IndexTheory.SpinCIndex.ScalarColumnLaplacian
import IndexTheory.SpinCIndex.ComplexChiralAlgebra
import IndexTheory.SpinCIndex.ComplexScalarHeatSource
import IndexTheory.SpinCIndex.ScalarColumnProduct
import IndexTheory.SpinCIndex.ComplexHeatSource
import IndexTheory.SpinCIndex.ComplexConnectionField
import IndexTheory.SpinCIndex.ComplexBlockOneForm
import IndexTheory.SpinCIndex.ParameterCoframeHom
import IndexTheory.SpinCIndex.ComplexHeatCoefficient
import IndexTheory.SpinCIndex.ComplexOperatorRegularity
import IndexTheory.SpinCIndex.CoordinateConnectionJet
import IndexTheory.SpinCIndex.ExponentialFrame
import IndexTheory.SpinCIndex.ExponentialDensity
import IndexTheory.SpinCIndex.ExponentialCovariantDerivative
import IndexTheory.SpinCIndex.ExponentialCoefficientTransport
import IndexTheory.SpinCIndex.RadialCoframe
import IndexTheory.SpinCIndex.CoframeHomSection
import IndexTheory.SpinCIndex.HeatCoefficientRegularity
import IndexTheory.SpinCIndex.HeatCoefficientTransport
import IndexTheory.SpinCIndex.RadialTransportCoherence
import IndexTheory.SpinCIndex.ConnectionColumnLaplacian
import IndexTheory.SpinCIndex.FiniteCoverPatching
import IndexTheory.SpinCIndex.DirectionalPullback
import IndexTheory.SpinCIndex.GaussianBundleBounds
import IndexTheory.SpinCIndex.OriginalSourceGradedCoefficient
import IndexTheory.SpinCIndex.ConnectionColumnFrame
import IndexTheory.SpinCIndex.ConnectionColumnCurvature
import IndexTheory.SpinCIndex.HermitianBundleMetric
import IndexTheory.SpinCIndex.SpectralCancellation
import IndexTheory.SpinCIndex.HeatMultiplicitySummability
import IndexTheory.SpinCIndex.SmoothEnergyCore
import IndexTheory.SpinCIndex.ComplexTrace
import IndexTheory.SpinCIndex.HeatTrace
import IndexTheory.SpinCIndex.EnergyHeatEigenvectors
import IndexTheory.SpinCIndex.KernelTraceIntegral

import IndexTheory.SpinCIndex.HeatSupertrace
import IndexTheory.SpinCIndex.EnergyEstimate
import IndexTheory.SpinCIndex.SpectralCutoff

import IndexTheory.SpinCIndex.HeatEvolution
import IndexTheory.SpinCIndex.HeatSpatialRegularity
import IndexTheory.SpinCIndex.DuhamelRemainder
import IndexTheory.SpinCIndex.LocalHeatAssembly
import IndexTheory.SpinCIndex.SmoothKernelTrace
import IndexTheory.SpinCIndex.KernelAction
import IndexTheory.SpinCIndex.SectionL2Comparison
import IndexTheory.SpinCIndex.SmoothKernelAction
import IndexTheory.SpinCIndex.SmoothResolvent
import IndexTheory.SpinCIndex.HeatJointContinuity
import IndexTheory.SpinCIndex.EnergyDuhamel
import IndexTheory.SpinCIndex.LiftedHeatDuhamel
import IndexTheory.SpinCIndex.EnergyHeatUniqueness
import IndexTheory.SpinCIndex.BundleWeightedHeat

import IndexTheory.SpinCIndex.SpectralHeatSmoothing
import IndexTheory.SpinCIndex.EnergyHeatSmoothing

import IndexTheory.SpinCIndex.BilinearSecondJet
import IndexTheory.SpinCIndex.WeightedRadialJet

import IndexTheory.SpinCIndex.RadialQuadraticJet

import IndexTheory.SpinCIndex.BundlePolynomialHeat
import IndexTheory.SpinCIndex.SmoothKernelColumn

import IndexTheory.SpinCIndex.KernelRowContinuity
import IndexTheory.SpinCIndex.KernelTimeLipschitz
import IndexTheory.SpinCIndex.KernelMovingTime
import IndexTheory.SpinCIndex.KernelGaussianInitial
import IndexTheory.SpinCIndex.RegularityKernelAction
import IndexTheory.SpinCIndex.RegularityHeatSummability

import IndexTheory.SpinCIndex.GaussianFamilyTail
import IndexTheory.SpinCIndex.GaussianTail
import IndexTheory.SpinCIndex.TransportCoefficientCenter
import IndexTheory.SpinCIndex.CoordinateGradedSource
import IndexTheory.SpinCIndex.GradedRadialCoefficient
import IndexTheory.SpinCIndex.RadialGauge
import IndexTheory.SpinCIndex.RadialConnectionTrace
import IndexTheory.SpinCIndex.GradedTraceDecomposition
import IndexTheory.SpinCIndex.TransportCoefficientLocality
import IndexTheory.SpinCIndex.ComplexBundleCalculus
import IndexTheory.SpinCIndex.ComplexParallelTransport
import IndexTheory.SpinCIndex.ComplexTransportCoefficient
import IndexTheory.SpinCIndex.TransportSourceRegularity

import IndexTheory.SpinCIndex.ConnectionCurveReparam
import IndexTheory.SpinCIndex.RadialParallelTransport
import IndexTheory.SpinCIndex.RadialConnectionGauge
import IndexTheory.SpinCIndex.RadialFrameParallel

import IndexTheory.SpinCIndex.CoordinateCalculus
import IndexTheory.SpinCIndex.CoordinateLaplacian

import IndexTheory.SpinCIndex.PulledTangentField
import IndexTheory.SpinCIndex.ComplexPulledTarget

import IndexTheory.SpinCIndex.ComplexChartConnection
import IndexTheory.SpinCIndex.MovingDirectionSource

import IndexTheory.SpinCIndex.PairedHeatSource

import IndexTheory.SpinCIndex.PairedPulledTarget
import IndexTheory.SpinCIndex.PairedPulledHeatSource

import IndexTheory.SpinCIndex.PairedRadialTransport

import IndexTheory.SpinCIndex.PairedLocalCoefficient

/-!
# Closed four-dimensional spin-c index development

This optional entry point exports nonzero-eigenspace pairing, convergent
spectral-sum cancellation, and the coercive energy resolvent with its weak and
smooth-core eigenspace comparisons. The same resolvent supplies a complex-linear
positive contraction heat semigroup and a basis-independent diagonal trace
under summability. It does not yet export a geometric smooth heat kernel,
H¹/Fredholm realization, local asymptotic expansion or either index formula.
The original smooth representatives and exact spectral reindexing now identify
both analytic heat traces; their supertrace is the original smooth kernel
difference. A separate original-Pro consumer derives Fredholmness and identifies
that difference with the independently defined quotient-cokernel index under
explicit geometric inputs. The current blueprint is in `SpinCIndex/`.

The spectral section kernel retains the actual fibers, converges in operator
norm under polynomial section bounds, and has the expected integrated complex
trace under the original L² normalization. A faithful lift of the same resolvent
power into a space with bounded evaluation now derives those section bounds and
identifies the kernel action with the same lifted heat. Full joint kernel
smoothness is not an input to that comparison. The geometric regularity lift
and the local parametrix identification remain open.
-/

/-!
Positive-time derivatives and all-order smooth time evolution are now proved
for the same heat family. Local-model spatial derivative estimates justify
termwise differentiation. The original smooth basis gives an integrable fiber
trace equal to the same analytic diagonal trace. Duhamel endpoint estimates,
complex-rank trace bounds and finite-measure integration give a quantitative
remainder route. The local assembly consumes a genuine coefficient expansion;
it does not manufacture that expansion or either geometric index theorem.

The original smooth square now determines the strong heat derivative without
heat summability. The original backwards-heat curve has its actual residual
as derivative. A faithful regularity-space inclusion and a bounded lift of
the same resolvent power transport this derivative into that regularity space;
this avoids unbounded point evaluation on L². The required geometric regularity
and actual parametrix curves remain explicit external inputs.

Graph-domain heat uniqueness now proves that an original solution with both
one-sided endpoint limits equals the same spectral heat. Uniform polynomial
bounds on actual local section extensions construct smooth representatives
in the original, possibly nontrivial bundle. Coordinate agreement must hold
on one neighborhood for every mode. Geometric production of these local
extensions and bounds remains open.

The local radial calculation now derives the graded second coefficient from
the displayed coordinate connection Laplacian and actual transport recursion
inputs. Radial gauge gives the half-curvature first connection jet; trace-free
curvature gives fieldwise connection-trace cancellation in a graded radial
frame. Centre values of the unchanged generic bundle recursion are proved
directly. Original chiral trace and frame-conjugation identities preserve the
complex trace. Actual prescribed-frame exponential charts, local coordinate
fields and their original radial jets now support the center connection-Laplacian
comparison. Original spin-curvature/potential and off-center source comparisons,
compact center families and the unconditional index formulas remain open.
-/

/-!
The actual fixed-center exponential phase, density ODE and radial covariant
identity now give every local coefficient transport equation and the exact
finite Gaussian residual. Smooth evaluation maps yield the required hom
sections and actual recursive coefficient/source regularity. With a genuinely
complex potential and the original complex connection law, the same recursion
is a smooth complex operator field and its leading original-fiber map is the
identity. The joint center families, original potential/square production,
cutoff extensions, uniform estimates and endpoints remain separate producers.
-/
