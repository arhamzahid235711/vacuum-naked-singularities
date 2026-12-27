# UE-004 direct control of Codazzi on the two physical charts

The ten modules in sources.sha256 extend annular.sha256 and codazzi.sha256. At 2026-12-27 14:36 UTC work/CutEstimateAudit.log records 4,795 project declarations including 3,494 proof constants, with kernel replay in work/CutEstimateReplay.log. All stages were rebuilt against the expanded Shell.Band definition.

In Vacuum.Cap.Comparison.Face, a Face is a pair of Lorentz metrics and tetrads in a common chart. The hypotheses of Cut.incoming and Cut.outgoing are a Round.Atlas for each metric at the same (u,v) and a Sample on each closed unit stereographic square. The sample consists of the classical normalized vacuum gauges at the point, first derivatives available, geometrySum ≤ ε² individually and 0≤ε≤1. The uniform constants are chosen on a single compact box containing all 0<u≤v/5, 1≤v≤2. There is no mixed curvature or difference norm input to these two theorems.

Write [G] for the sum of the integrals over the two chart squares. All expressions below are squared norms. The conclusions are

    [|δBm|² + |∂θδBm|²] ≤ C [|∂θδtrN/2|² + spend],
    [|∂θδCm|²] ≤ C [|δCbar|² + |∂θδCbar|² + spend].

Here spend = bulk + ε² (|u/v|^(-2/3) difference + gradients) + first. The quantity difference is the sum of all squared scaled connection and velocity gaps, as in Annular. The gradients are of all four physical shape components. First is the squared boost gap plus the two gaps in E_i^0/u. Their improved transport is still needed to absorb the estimates.

The proof uses the actual normal equations for both scalar and shear, retaining u²|δW₀|² ≤ 4 bulk. The other term involving a differentiated shape multiplies a velocity gap. The individual conormal geometrySum bound controls that term directly, including the order-one derivative of the flat expansion multiplied by δE_i^0/u. This avoids using mixed extreme estimates in the Codazzi step. The latter still occur in the main signed comparison current.
