import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s2 : Sector := tomaSector% "datos/U-s2.sec"
private theorem s2f0 : s2.bien maestro := by decide +kernel
private theorem s2f1 : s2.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s2f2 : s2.busca maestro s2.grupo.t.a s2.grupo.d.a s2.grupo.a := by decide +kernel
private theorem s2f3 : s2.busca maestro s2.grupo.t.b s2.grupo.d.b s2.grupo.l := by decide +kernel
private theorem s2f4 : s2.busca maestro s2.grupo.t.c s2.grupo.d.c s2.grupo.c := by decide +kernel
private theorem s2f5 : enlaza maestro s2.grupo.t s2.grupo.d 1 s2.grupo.u := by decide +kernel
private theorem s2f6 : enlaza maestro s2.grupo.t s2.grupo.d 2 s2.grupo.v := by decide +kernel
private theorem s2f7 : enlaza maestro s2.grupo.t s2.grupo.d 3 s2.grupo.w := by decide +kernel
private theorem s2f8 : exporta maestro s2.grupo.k s2.grupo.t s2.grupo.p := by decide +kernel

private theorem control2 : Completa maestro s2 :=
  ⟨s2f0,s2f1,s2f2,s2f3,s2f4,s2f5,s2f6,s2f7,s2f8⟩

noncomputable def bloque2 : Lote := ⟨s2.grupo.k,s2.grupo.p⟩
theorem valida2 : Lote.vale maestro bloque2 := control2.serie
#print axioms valida2

end Particion592.Nucleo.Superior
