import SpecialNumbers

/-!
Emit a small, fixed set of exact results using the literal definitions proved
in Lean. The comparison script separately evaluates the same inputs by two
different Python algorithms. No theorem relies on these samples.
-/
open SpecialNumbers

private def allowedBit (c : ℤ) (n z q : ℕ) : ℕ := by
  let P := maskZ c (unpack n z) q
  have : Decidable P := by unfold P maskZ hitZ; infer_instance
  exact if P then 1 else 0

private def line (ns : List ℕ) : IO Unit :=
  IO.println ("CHECK " ++ String.intercalate " " (ns.map toString))

#eval line <| ([0, 1] : List ℤ).flatMap fun c =>
  (List.range 4).flatMap fun n =>
    (List.range (4 * 2^n + 1)).map fun z => prefixCost c n z

#eval line <| ([0, 1] : List ℤ).flatMap fun c =>
  (List.range 6).flatMap fun n =>
    (List.range (5 * 2^n + 1)).flatMap fun z =>
      (List.range 24).map fun q => allowedBit c n z q

#eval line <| (List.range 128).map cutoff

#eval line <| ([0, 1] : List ℤ).flatMap fun c =>
  (List.range 15).map fun z =>
    if test c (unpack 2 z) 2 1 then 1 else 0

#eval line <| ([0, 1] : List ℤ).flatMap fun c =>
  (List.range 6).flatMap fun n =>
    (List.range (5 * 2^n + 1)).flatMap fun z =>
      (List.range 24).map fun q => if Fast.allowed c n z q then 1 else 0

private def seedCases : List (ℤ × ℕ × ℤ) :=
  [(0,4,25), (1,4,25), (1,5,51), (1,6,103), (0,4,16), (0,4,22)]

#eval line <| seedCases.map fun (c, n, z) =>
    if Fast.seedFits c n z 2 then 1 else 0

private def cappedCases : List (ℤ × ℕ × ℤ) :=
  [(0,32,6949403065), (1,32,6949403065), (0,32,2^32), (0,32,10*2^32), (1,32,2^33)]

#eval line <| cappedCases.map fun (c, n, z) => Fast.fastCost c n z

private def longCheck (n : ℕ) : List ℕ :=
  let init := fun i => ([1, 3, 8, 21] : List ℕ)[i]?.getD 0
  let table := Fast.grow init (Fast.den init 2) (Fast.nums init 2) n
  let term := Fast.readTable table (n+1)
  [table.size, term.log2 + 1, term % 1021]

#eval line <| [120, 2048, 8192].flatMap longCheck


#eval line <| ([0, 1] : List ℤ).flatMap fun c =>
  (List.range 13).flatMap fun n =>
    [0, 2^n, 3*2^n/2, 2*2^n, 5*2^n/2, 4*2^n, 10*2^n].map fun z =>
      Codes.firstCode c n z

private def trialCases : List (ℤ × ℕ × ℤ × ℕ) :=
  [(0,32,6949403065,1048709), (1,32,6949403065,1048709), (0,8,414,5), (0,9,828,5),
   (0,24,2^25,3), (1,24,2^25,3), (0,0,0,40), (0,1,0,40), (0,2,0,40),
   (1,3,16,15), (0,15,0,139), (0,5,0,0), (0,7,0,7), (0,20,0,63)]

#eval line <| trialCases.map fun (c, n, z, j) =>
  if Codes.Trial c n z j then 1 else 0

#eval line <| [3, 5, 15, 40, 1048709].flatMap fun j =>
  (List.range 8).map (Codes.word j)

#eval line <| ([0, 1] : List ℤ).flatMap fun c =>
  (List.range 4).flatMap fun k =>
    [0, 1, 2, 3, 8, 15, 23, 32].flatMap fun n =>
      [2^n, 3*2^n/2, 2*2^n, 5*2^n/2, 4*2^n, 10*2^n].map fun z =>
        Codes.byOrder k c n z
