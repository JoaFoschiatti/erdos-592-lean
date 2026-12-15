import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s21 : Sector := tomaSector% "datos/U-s21.sec"
private theorem s21f0 : s21.bien maestro := by decide +kernel
private theorem s21f1 : s21.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s21f2 : s21.busca maestro s21.grupo.t.a s21.grupo.d.a s21.grupo.a := by decide +kernel
private theorem s21f3 : s21.busca maestro s21.grupo.t.b s21.grupo.d.b s21.grupo.l := by decide +kernel
private theorem s21f4 : s21.busca maestro s21.grupo.t.c s21.grupo.d.c s21.grupo.c := by decide +kernel
private theorem s21f5 : enlaza maestro s21.grupo.t s21.grupo.d 1 s21.grupo.u := by decide +kernel
private theorem s21f6 : enlaza maestro s21.grupo.t s21.grupo.d 2 s21.grupo.v := by decide +kernel
private theorem s21f7 : enlaza maestro s21.grupo.t s21.grupo.d 3 s21.grupo.w := by decide +kernel
private theorem s21f8 : exporta maestro s21.grupo.k s21.grupo.t s21.grupo.p := by decide +kernel

private theorem control21 : Completa maestro s21 :=
  ⟨s21f0,s21f1,s21f2,s21f3,s21f4,s21f5,s21f6,s21f7,s21f8⟩

noncomputable def bloque21 : Lote := ⟨s21.grupo.k,s21.grupo.p⟩
theorem valida21 : Lote.vale maestro bloque21 := control21.serie
#print axioms valida21

end Particion592.Nucleo.Superior
