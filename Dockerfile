FROM python:3.14.11-slim
RUN apt-get update && apt-get install -y --no-install-recommends gcc g++ make git ca-certificates zlib1g-dev time && rm -rf /var/lib/apt/lists/*
RUN pip install --no-cache-dir numpy==2.5.5 scipy==1.18.1 ortools==9.15.6755 python-sat==1.9.dev25
RUN git clone https://github.com/marijnheule/drat-trim /opt/drat-trim && cd /opt/drat-trim && git rev-parse HEAD > COMMIT && gcc -O2 -D_GNU_SOURCE -o drat-trim drat-trim.c && gcc -O2 -D_GNU_SOURCE -o lrat-check lrat-check.c && cp drat-trim lrat-check /usr/local/bin/
WORKDIR /work/ha05
