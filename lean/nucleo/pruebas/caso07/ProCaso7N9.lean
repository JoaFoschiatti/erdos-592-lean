import LocCaso7
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso7
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg9extra : Nat := tomaNumero% "datos/P7-9.extra"
noncomputable def pg9M : Mundo := presenta baseL 9 pg9extra

private noncomputable def pg9G : Grupo := tomaGrupo% "datos/P7-9.serie"
private theorem pg9Gf0 : pg9G.t.bien pg9M.n pg9M.w := by decide +kernel
private theorem pg9Gf1 : buscar pg9M pg9G.b pg9G.mascara pg9G.t.a pg9G.d.a pg9G.a := by decide +kernel
private theorem pg9Gf2 : buscar pg9M pg9G.b pg9G.mascara pg9G.t.b pg9G.d.b pg9G.l := by decide +kernel
private theorem pg9Gf3 : buscar pg9M pg9G.b pg9G.mascara pg9G.t.c pg9G.d.c pg9G.c := by decide +kernel
private theorem pg9Gf4 : enlaza pg9M pg9G.t pg9G.d 1 pg9G.u := by decide +kernel
private theorem pg9Gf5 : enlaza pg9M pg9G.t pg9G.d 2 pg9G.v := by decide +kernel
private theorem pg9Gf6 : enlaza pg9M pg9G.t pg9G.d 3 pg9G.w := by decide +kernel
private theorem reglaspg9G : Reglas pg9M pg9G :=
  ⟨pg9Gf0,pg9Gf1,pg9Gf2,pg9Gf3,pg9Gf4,pg9Gf5,pg9Gf6⟩

private noncomputable def pg9F : Placa := tomaPlaca% "datos/P7-9.placa"
private theorem pg9Ff0 : pg9F.normal := by decide +kernel
private theorem pg9Ff1 : sinLetras pg9F.n pg9F.nodos := by decide +kernel
private theorem pg9Ff2 : pg9F.giros := by decide +kernel
private theorem pg9Ff3 : seguidas pg9F.m pg9F.nodos pg9F.cola pg9F.reforzar := by decide +kernel
private theorem pg9Ff4 : presenteEn pg9F.n pg9F.nodos pg9F.pago pg9F.acierto := by decide +kernel
private theorem pg9Ff5 : presenteEn pg9F.n pg9F.nodos pg9F.falta pg9F.fallo := by decide +kernel
private theorem pg9Ff6 : buscar pg9M pg9G.b pg9G.mascara pg9F.idiomas pg9F.destinos pg9F.busqueda := by decide +kernel
private theorem pg9Ff7 : saltos pg9M pg9F.n pg9F.nodos pg9F.falta pg9F.idiomas pg9F.destinos := by decide +kernel
private theorem pg9Ff8 : bordes pg9M.n pg9F.n pg9G.t pg9F.nodos pg9F.pago pg9F.cola := by decide +kernel
private theorem pg9Ff9 : pg9F.publica := by decide +kernel
private theorem listapg9F : Lista pg9M pg9G pg9F :=
  ⟨pg9Ff0,pg9Ff1,pg9Ff2,pg9Ff3,pg9Ff4,pg9Ff5,pg9Ff6,pg9Ff7,pg9Ff8,pg9Ff9⟩

private noncomputable def pg9T : TablaProducto := tomaProducto% "datos/P7-9.prod"
private theorem pg9Tf0 : pg9M.w=28 := by decide +kernel
private theorem pg9Tf1 : acaba pg9M.n pg9T.t := by decide +kernel
private theorem pg9Tf2 : registro pg9M.m pg9T.inicio.cant pg9T.t pg9T.inicio.datos := by decide +kernel
private theorem pg9Tf3 : indica pg9M.m pg9T.lista pg9T.inicio.control := by decide +kernel
private theorem pg9Tf4 : carga pg9M.m pg9T.lista pg9T.t pg9T.v pg9T.completar := by decide +kernel
private theorem pg9Tf5 : buscar pg9M pg9T.b pg9T.mascara pg9T.t.a pg9T.d.x pg9T.da := by decide +kernel
private theorem pg9Tf6 : buscar pg9M pg9T.b pg9T.mascara pg9T.t.b pg9T.d.y pg9T.db := by decide +kernel
private theorem pg9Tf7 : enLetra pg9M pg9T.t pg9T.d 1 pg9T.uno := by decide +kernel
private theorem pg9Tf8 : enLetra pg9M pg9T.t pg9T.d 2 pg9T.dos := by decide +kernel
private theorem pg9Tf9 : enLetra pg9M pg9T.t pg9T.d 3 pg9T.tres := by decide +kernel
private theorem pg9Tf10 : porTres pg9M pg9T.t pg9T.v pg9T.d pg9T.separador := by decide +kernel
private theorem prodpg9T : Probada pg9M pg9T :=
  ⟨pg9Tf0,pg9Tf1,pg9Tf2,pg9Tf3,pg9Tf4,pg9Tf5,pg9Tf6,pg9Tf7,pg9Tf8,pg9Tf9,pg9Tf10⟩

private noncomputable def pg9Y0 : Coleccion Testigo := tomaTestigos% "datos/P7-9-0.ped"
private theorem okpg9Y0 : pg9Y0.todas
    (Testigo.ver columnas pg9F.carta pg9T.inicio sinGiros) := by decide +kernel

private noncomputable def pg9Y1 : Coleccion Testigo := tomaTestigos% "datos/P7-9-1.ped"
private theorem okpg9Y1 : pg9Y1.todas
    (Testigo.ver columnas pg9F.carta pg9T.inicio sinGiros) := by decide +kernel

private noncomputable def pg9Y2 : Coleccion Testigo := tomaTestigos% "datos/P7-9-2.ped"
private theorem okpg9Y2 : pg9Y2.todas
    (Testigo.ver columnas pg9F.carta pg9T.inicio sinGiros) := by decide +kernel

private noncomputable def pg9Y3 : Coleccion Testigo := tomaTestigos% "datos/P7-9-3.ped"
private theorem okpg9Y3 : pg9Y3.todas
    (Testigo.ver columnas pg9F.carta pg9T.inicio sinGiros) := by decide +kernel

private noncomputable def pg9Y4 : Coleccion Testigo := tomaTestigos% "datos/P7-9-4.ped"
private theorem okpg9Y4 : pg9Y4.todas
    (Testigo.ver columnas pg9F.carta pg9T.inicio sinGiros) := by decide +kernel

private noncomputable def pg9Y5 : Coleccion Testigo := tomaTestigos% "datos/P7-9-5.ped"
private theorem okpg9Y5 : pg9Y5.todas
    (Testigo.ver columnas pg9F.carta pg9T.inicio sinGiros) := by decide +kernel

noncomputable def pg9Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg9Y0) (Coleccion.rama (bancoP pg9Y1) (bancoP pg9Y2))) (Coleccion.rama (bancoP pg9Y3) (Coleccion.rama (bancoP pg9Y4) (bancoP pg9Y5))))

theorem pg9Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg9M A 9) :
    Acredita (Excepcion A columnas) pg9Banco := by
  have a := listapg9F.menu reglaspg9G (M:=A) h
  have u := prodpg9T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg9Y0) (acreditar (aceptaP z a u (no_gira _) okpg9Y1) (aceptaP z a u (no_gira _) okpg9Y2))) (acreditar (aceptaP z a u (no_gira _) okpg9Y3) (acreditar (aceptaP z a u (no_gira _) okpg9Y4) (aceptaP z a u (no_gira _) okpg9Y5))))

#print axioms pg9Verificado

end Particion592.Nucleo.Caso7
