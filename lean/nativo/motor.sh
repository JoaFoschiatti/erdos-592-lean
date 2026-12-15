# Este archivo lo cargan comprobar_datos.sh y comprobar_todo.sh.
# Se ejecuta en la carpeta temporal del script que lo invoca.
function verificar_textos_592() {
    local fuente=$1 modo=$2 nombre
    local -a lista objetos
    lista=(Reflejo LecturaFisica Fase Turnos Calendario TresLecturas Clausulas
           Motores Tabular Instrucciones PasoLectura LectorNumerico Recetas
           Inversos Columnas Alcance Restar Textos Restringir Unitarias Comprobar)
    objetos=()
    mkdir -p compilado
    for nombre in "${lista[@]}"; do
        cp -- "$fuente/$nombre.lean" .
        if [[ "$modo" = interprete ]]; then
            lean -j1 -s65536 -DwarningAsError=true --root="$PWD" -o "$nombre.olean" "$PWD/$nombre.lean"
            continue
        fi
        lean -j1 -s65536 -DwarningAsError=true --root="$PWD" -o "$nombre.olean" \
          -c "compilado/$nombre.c" "$PWD/$nombre.lean"
        if [[ "$modo" = nativo ]]; then
            leanc -O3 -DLEAN_EXPORTING -fPIC -c "compilado/$nombre.c" -o "compilado/$nombre.o"
        else
            leanc -O3 -c "compilado/$nombre.c" -o "compilado/$nombre.o"
        fi
        objetos+=("compilado/$nombre.o")
    done
    cp -- "$fuente"/../verificacion/{dominios,perfiles,factores}.txt .
    if [[ "$modo" = nativo ]]; then
        cp -- "$fuente/nativo/DatosNativos.lean" .
        leanc -shared -o compilado/verificador.so "${objetos[@]}"
        lean -j1 -s65536 -DwarningAsError=true --root="$PWD" \
          --load-dynlib="$PWD/compilado/verificador.so" -o DatosNativos.olean "$PWD/DatosNativos.lean"
    elif [[ "$modo" = interprete ]]; then
        cp -- "$fuente/nativo/Correr.lean" .
        lean -j1 -s131072 -DwarningAsError=true --root="$PWD" --run "$PWD/Correr.lean" \
          "$PWD/dominios.txt" "$PWD/perfiles.txt" "$PWD/factores.txt"
    else
        cp -- "$fuente/nativo/Correr.lean" .
        lean -j1 -DwarningAsError=true --root="$PWD" -c compilado/Correr.c "$PWD/Correr.lean"
        leanc -O3 -c compilado/Correr.c -o compilado/Correr.o
        leanc -O3 -o compilado/comprobar "${objetos[@]}" compilado/Correr.o
        compilado/comprobar dominios.txt perfiles.txt factores.txt
    fi
}
