# Detail-energy probe

Numerical check of Gram-Schmidt detail energies for the click-atom family, and of the prime-pair rule `e_{pq} ?=? e_p e_q / e_1`.

This directory reports finite computations only. It does not prove or disprove RH.

```bash
python3 rh-probe/rh_probe.py --N-max 80
python3 rh-probe/detail_energies.py --N-max 80 --artifacts rh-probe/artifacts.npz
```

`rh_probe.py` writes `W(u)` and `b_vec` to `artifacts.npz`. `detail_energies.py` writes `detail_energy_results.json`. The recorded numbers are in `results.md`.
