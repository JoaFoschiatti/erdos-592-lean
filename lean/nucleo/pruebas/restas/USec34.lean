import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s34 : Sector := tomaSector% "datos/U-s34.sec"
private theorem s34f0 : s34.bien maestro := by decide +kernel
private theorem s34f1 : s34.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s34f2 : s34.busca maestro s34.grupo.t.a s34.grupo.d.a s34.grupo.a := by decide +kernel
private theorem s34f3 : s34.busca maestro s34.grupo.t.b s34.grupo.d.b s34.grupo.l := by decide +kernel
private theorem s34f4 : s34.busca maestro s34.grupo.t.c s34.grupo.d.c s34.grupo.c := by decide +kernel
private theorem s34f5 : enlaza maestro s34.grupo.t s34.grupo.d 1 s34.grupo.u := by decide +kernel
private theorem s34f6 : enlaza maestro s34.grupo.t s34.grupo.d 2 s34.grupo.v := by decide +kernel
private theorem s34f7 : enlaza maestro s34.grupo.t s34.grupo.d 3 s34.grupo.w := by decide +kernel
private theorem s34f8 : exporta maestro s34.grupo.k s34.grupo.t s34.grupo.p := by decide +kernel

private theorem control34 : Completa maestro s34 :=
  ⟨s34f0,s34f1,s34f2,s34f3,s34f4,s34f5,s34f6,s34f7,s34f8⟩

noncomputable def bloque34 : Lote := ⟨s34.grupo.k,s34.grupo.p⟩
theorem valida34 : Lote.vale maestro bloque34 := control34.serie
#print axioms valida34

end Particion592.Nucleo.Superior
