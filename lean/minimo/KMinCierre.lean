import KMinTestigo

/-!
# Cota de quince comprobada sin evaluación nativa

En cada nombre de cuatro cifras se dan el actor, la altura y el modo de
cada una de las dos parejas incidentes. Los casos con ambos modos menores
que dos se cierran por definición, pues no consumen ningún tramo.
-/
namespace Particion592.Reflejo.Minimo
set_option maxHeartbeats 8000000
set_option maxRecDepth 65000

private theorem tres {q : Fin 3 → Prop} (a : q 0) (b : q 1) (c : q 2) : ∀ i, q i := by
  intro i
  rcases (show ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 by decide) i with rfl|rfl|rfl <;> assumption

private theorem cuatro {q : Fin 4 → Prop} (a : q 0) (b : q 1) (c : q 2) (d : q 3) : ∀ i, q i := by
  intro i
  rcases (show ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 by decide) i with
    rfl|rfl|rfl|rfl <;> assumption

private theorem p0102 : prueba 0 1 0 2 = true := by decide +kernel
private theorem p0103 : prueba 0 1 0 3 = true := by decide +kernel
private theorem p0112 : prueba 0 1 1 2 = true := by decide +kernel
private theorem p0113 : prueba 0 1 1 3 = true := by decide +kernel
private theorem p0120 : prueba 0 1 2 0 = true := by decide +kernel
private theorem p0121 : prueba 0 1 2 1 = true := by decide +kernel
private theorem p0122 : prueba 0 1 2 2 = true := by decide +kernel
private theorem p0123 : prueba 0 1 2 3 = true := by decide +kernel
private theorem p0130 : prueba 0 1 3 0 = true := by decide +kernel
private theorem p0131 : prueba 0 1 3 1 = true := by decide +kernel
private theorem p0132 : prueba 0 1 3 2 = true := by decide +kernel
private theorem p0133 : prueba 0 1 3 3 = true := by decide +kernel
private theorem p0202 : prueba 0 2 0 2 = true := by decide +kernel
private theorem p0203 : prueba 0 2 0 3 = true := by decide +kernel
private theorem p0212 : prueba 0 2 1 2 = true := by decide +kernel
private theorem p0213 : prueba 0 2 1 3 = true := by decide +kernel
private theorem p0220 : prueba 0 2 2 0 = true := by decide +kernel
private theorem p0221 : prueba 0 2 2 1 = true := by decide +kernel
private theorem p0222 : prueba 0 2 2 2 = true := by decide +kernel
private theorem p0223 : prueba 0 2 2 3 = true := by decide +kernel
private theorem p0230 : prueba 0 2 3 0 = true := by decide +kernel
private theorem p0231 : prueba 0 2 3 1 = true := by decide +kernel
private theorem p0232 : prueba 0 2 3 2 = true := by decide +kernel
private theorem p0233 : prueba 0 2 3 3 = true := by decide +kernel
private theorem p0302 : prueba 0 3 0 2 = true := by decide +kernel
private theorem p0303 : prueba 0 3 0 3 = true := by decide +kernel
private theorem p0312 : prueba 0 3 1 2 = true := by decide +kernel
private theorem p0313 : prueba 0 3 1 3 = true := by decide +kernel
private theorem p0320 : prueba 0 3 2 0 = true := by decide +kernel
private theorem p0321 : prueba 0 3 2 1 = true := by decide +kernel
private theorem p0322 : prueba 0 3 2 2 = true := by decide +kernel
private theorem p0323 : prueba 0 3 2 3 = true := by decide +kernel
private theorem p0330 : prueba 0 3 3 0 = true := by decide +kernel
private theorem p0331 : prueba 0 3 3 1 = true := by decide +kernel
private theorem p0332 : prueba 0 3 3 2 = true := by decide +kernel
private theorem p0333 : prueba 0 3 3 3 = true := by decide +kernel
private theorem p1102 : prueba 1 1 0 2 = true := by decide +kernel
private theorem p1103 : prueba 1 1 0 3 = true := by decide +kernel
private theorem p1112 : prueba 1 1 1 2 = true := by decide +kernel
private theorem p1113 : prueba 1 1 1 3 = true := by decide +kernel
private theorem p1120 : prueba 1 1 2 0 = true := by decide +kernel
private theorem p1121 : prueba 1 1 2 1 = true := by decide +kernel
private theorem p1122 : prueba 1 1 2 2 = true := by decide +kernel
private theorem p1123 : prueba 1 1 2 3 = true := by decide +kernel
private theorem p1130 : prueba 1 1 3 0 = true := by decide +kernel
private theorem p1131 : prueba 1 1 3 1 = true := by decide +kernel
private theorem p1132 : prueba 1 1 3 2 = true := by decide +kernel
private theorem p1133 : prueba 1 1 3 3 = true := by decide +kernel
private theorem p1202 : prueba 1 2 0 2 = true := by decide +kernel
private theorem p1203 : prueba 1 2 0 3 = true := by decide +kernel
private theorem p1212 : prueba 1 2 1 2 = true := by decide +kernel
private theorem p1213 : prueba 1 2 1 3 = true := by decide +kernel
private theorem p1220 : prueba 1 2 2 0 = true := by decide +kernel
private theorem p1221 : prueba 1 2 2 1 = true := by decide +kernel
private theorem p1222 : prueba 1 2 2 2 = true := by decide +kernel
private theorem p1223 : prueba 1 2 2 3 = true := by decide +kernel
private theorem p1230 : prueba 1 2 3 0 = true := by decide +kernel
private theorem p1231 : prueba 1 2 3 1 = true := by decide +kernel
private theorem p1232 : prueba 1 2 3 2 = true := by decide +kernel
private theorem p1233 : prueba 1 2 3 3 = true := by decide +kernel
private theorem p1302 : prueba 1 3 0 2 = true := by decide +kernel
private theorem p1303 : prueba 1 3 0 3 = true := by decide +kernel
private theorem p1312 : prueba 1 3 1 2 = true := by decide +kernel
private theorem p1313 : prueba 1 3 1 3 = true := by decide +kernel
private theorem p1320 : prueba 1 3 2 0 = true := by decide +kernel
private theorem p1321 : prueba 1 3 2 1 = true := by decide +kernel
private theorem p1322 : prueba 1 3 2 2 = true := by decide +kernel
private theorem p1323 : prueba 1 3 2 3 = true := by decide +kernel
private theorem p1330 : prueba 1 3 3 0 = true := by decide +kernel
private theorem p1331 : prueba 1 3 3 1 = true := by decide +kernel
private theorem p1332 : prueba 1 3 3 2 = true := by decide +kernel
private theorem p1333 : prueba 1 3 3 3 = true := by decide +kernel
private theorem p2102 : prueba 2 1 0 2 = true := by decide +kernel
private theorem p2103 : prueba 2 1 0 3 = true := by decide +kernel
private theorem p2112 : prueba 2 1 1 2 = true := by decide +kernel
private theorem p2113 : prueba 2 1 1 3 = true := by decide +kernel
private theorem p2120 : prueba 2 1 2 0 = true := by decide +kernel
private theorem p2121 : prueba 2 1 2 1 = true := by decide +kernel
private theorem p2122 : prueba 2 1 2 2 = true := by decide +kernel
private theorem p2123 : prueba 2 1 2 3 = true := by decide +kernel
private theorem p2130 : prueba 2 1 3 0 = true := by decide +kernel
private theorem p2131 : prueba 2 1 3 1 = true := by decide +kernel
private theorem p2132 : prueba 2 1 3 2 = true := by decide +kernel
private theorem p2133 : prueba 2 1 3 3 = true := by decide +kernel
private theorem p2202 : prueba 2 2 0 2 = true := by decide +kernel
private theorem p2203 : prueba 2 2 0 3 = true := by decide +kernel
private theorem p2212 : prueba 2 2 1 2 = true := by decide +kernel
private theorem p2213 : prueba 2 2 1 3 = true := by decide +kernel
private theorem p2220 : prueba 2 2 2 0 = true := by decide +kernel
private theorem p2221 : prueba 2 2 2 1 = true := by decide +kernel
private theorem p2222 : prueba 2 2 2 2 = true := by decide +kernel
private theorem p2223 : prueba 2 2 2 3 = true := by decide +kernel
private theorem p2230 : prueba 2 2 3 0 = true := by decide +kernel
private theorem p2231 : prueba 2 2 3 1 = true := by decide +kernel
private theorem p2232 : prueba 2 2 3 2 = true := by decide +kernel
private theorem p2233 : prueba 2 2 3 3 = true := by decide +kernel
private theorem p2302 : prueba 2 3 0 2 = true := by decide +kernel
private theorem p2303 : prueba 2 3 0 3 = true := by decide +kernel
private theorem p2312 : prueba 2 3 1 2 = true := by decide +kernel
private theorem p2313 : prueba 2 3 1 3 = true := by decide +kernel
private theorem p2320 : prueba 2 3 2 0 = true := by decide +kernel
private theorem p2321 : prueba 2 3 2 1 = true := by decide +kernel
private theorem p2322 : prueba 2 3 2 2 = true := by decide +kernel
private theorem p2323 : prueba 2 3 2 3 = true := by decide +kernel
private theorem p2330 : prueba 2 3 3 0 = true := by decide +kernel
private theorem p2331 : prueba 2 3 3 1 = true := by decide +kernel
private theorem p2332 : prueba 2 3 3 2 = true := by decide +kernel
private theorem p2333 : prueba 2 3 3 3 = true := by decide +kernel

private theorem todas : Completo (conBordes ejemplo) 291 9 planos := tres
  (tres
    (cuatro
      (cuatro rfl rfl p0102 p0103)
      (cuatro rfl rfl p0112 p0113)
      (cuatro p0120 p0121 p0122 p0123)
      (cuatro p0130 p0131 p0132 p0133))
    (cuatro
      (cuatro rfl rfl p0202 p0203)
      (cuatro rfl rfl p0212 p0213)
      (cuatro p0220 p0221 p0222 p0223)
      (cuatro p0230 p0231 p0232 p0233))
    (cuatro
      (cuatro rfl rfl p0302 p0303)
      (cuatro rfl rfl p0312 p0313)
      (cuatro p0320 p0321 p0322 p0323)
      (cuatro p0330 p0331 p0332 p0333)))
  (tres
    (cuatro
      (cuatro rfl rfl p1102 p1103)
      (cuatro rfl rfl p1112 p1113)
      (cuatro p1120 p1121 p1122 p1123)
      (cuatro p1130 p1131 p1132 p1133))
    (cuatro
      (cuatro rfl rfl p1202 p1203)
      (cuatro rfl rfl p1212 p1213)
      (cuatro p1220 p1221 p1222 p1223)
      (cuatro p1230 p1231 p1232 p1233))
    (cuatro
      (cuatro rfl rfl p1302 p1303)
      (cuatro rfl rfl p1312 p1313)
      (cuatro p1320 p1321 p1322 p1323)
      (cuatro p1330 p1331 p1332 p1333)))
  (tres
    (cuatro
      (cuatro rfl rfl p2102 p2103)
      (cuatro rfl rfl p2112 p2113)
      (cuatro p2120 p2121 p2122 p2123)
      (cuatro p2130 p2131 p2132 p2133))
    (cuatro
      (cuatro rfl rfl p2202 p2203)
      (cuatro rfl rfl p2212 p2213)
      (cuatro p2220 p2221 p2222 p2223)
      (cuatro p2230 p2231 p2232 p2233))
    (cuatro
      (cuatro rfl rfl p2302 p2303)
      (cuatro rfl rfl p2312 p2313)
      (cuatro p2320 p2321 p2322 p2323)
      (cuatro p2330 p2331 p2332 p2333)))

theorem minimo_quince {D : Nat} (e : realizable ejemplo D) : 15 ≤ D :=
  inferior (obtener (by decide) (by decide) todas) (by decide) inicialmente finalmente e

theorem catorce_no_bastan : ¬realizable ejemplo 14 :=
  fun e => (by decide : ¬(15≤14)) (minimo_quince e)

end Particion592.Reflejo.Minimo
#check Particion592.Reflejo.Minimo.minimo_quince
#print axioms Particion592.Reflejo.Minimo.catorce_no_bastan
