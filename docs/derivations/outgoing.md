# Both angular recoveries in UE-004

The four modules in [source inventory](../../verification/records/outgoing.sha256) extend [initial recovery](initial.md) by 423 lines. The last entry is Vacuum.Cap.Comparison.Sheet.angular_recovery in LaterSheet.lean. Local declaration audit [declaration audit](../../verification/records/outgoing-audit.txt) passed with 5,811 project declarations and 4,245 proof constants and the kernel replay in [kernel log](../../verification/records/outgoing-replay.txt) passed.

Under the identical assumptions of Sheet.incoming_gain, using X and A from initial.md, the result is

    ∑ ∫ (A + gradients) ≤ C ∑ ∫ X.

The integrals are on the complete positive sheet and the sum is over both charts. The four gradient terms include the angular derivative of both real components of the full outgoing trace pair. The transport of the outgoing shear difference uses its exact curvature-free equation and recovers both the value and angular derivative uniformly on each incoming ray. Then the two-cut Hodge estimate in the opposite direction yields the remaining scalar gradient. The constants are uniform over all physical fields and scaled cuts.

The same X appears on the right, including the ε² weighted metric and angular terms which must still be absorbed after full ray recovery. The proof has not assumed or obtained the global uniqueness conclusion at this stage.
