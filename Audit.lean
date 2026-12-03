import DecimalCubes

-- These types use mathlib's decimal digits, not a custom digit predicate.
#check DecimalCubes.decimal_expansion
#check DecimalCubes.least_digit
#check DecimalCubes.oeis_A333206
#check DecimalCubes.infinitely_many_cubes
#check DecimalCubes.non_nines_exact

#print axioms DecimalCubes.decimal_expansion
#print axioms DecimalCubes.digit_count
#print axioms DecimalCubes.least_digit
#print axioms DecimalCubes.oeis_A333206
#print axioms DecimalCubes.infinitely_many_roots
#print axioms DecimalCubes.infinitely_many_cubes
#print axioms DecimalCubes.non_nines_exact

-- OEIS A291642 uses the same decimal digit function with minimum exactly three.
#check DecimalCubes.MinimumThree.decimal_expansion
#check DecimalCubes.MinimumThree.digit_count
#check DecimalCubes.MinimumThree.least_digit
#check DecimalCubes.MinimumThree.oeis_A291642
#check DecimalCubes.MinimumThree.infinitely_many_cubes

#print axioms DecimalCubes.MinimumThree.decimal_expansion
#print axioms DecimalCubes.MinimumThree.digit_count
#print axioms DecimalCubes.MinimumThree.least_digit
#print axioms DecimalCubes.MinimumThree.oeis_A291642
#print axioms DecimalCubes.MinimumThree.infinitely_many_cubes
