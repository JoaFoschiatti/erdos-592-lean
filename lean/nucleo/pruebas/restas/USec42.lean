import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s42 : Sector := tomaSector% "datos/U-s42.sec"
private theorem s42f0 : s42.bien maestro := by decide +kernel
private theorem s42f1 : s42.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s42f2 : s42.busca maestro s42.grupo.t.a s42.grupo.d.a s42.grupo.a := by decide +kernel
private theorem s42f3 : s42.busca maestro s42.grupo.t.b s42.grupo.d.b s42.grupo.l := by decide +kernel
private theorem s42f4 : s42.busca maestro s42.grupo.t.c s42.grupo.d.c s42.grupo.c := by decide +kernel
private theorem s42f5 : enlaza maestro s42.grupo.t s42.grupo.d 1 s42.grupo.u := by decide +kernel
private theorem s42f6 : enlaza maestro s42.grupo.t s42.grupo.d 2 s42.grupo.v := by decide +kernel
private theorem s42f7 : enlaza maestro s42.grupo.t s42.grupo.d 3 s42.grupo.w := by decide +kernel
private theorem s42f8 : exporta maestro s42.grupo.k s42.grupo.t s42.grupo.p := by decide +kernel

private theorem control42 : Completa maestro s42 :=
  ⟨s42f0,s42f1,s42f2,s42f3,s42f4,s42f5,s42f6,s42f7,s42f8⟩

noncomputable def bloque42 : Lote := ⟨s42.grupo.k,s42.grupo.p⟩
theorem valida42 : Lote.vale maestro bloque42 := control42.serie
#print axioms valida42

end Particion592.Nucleo.Superior
